# Where high abc quality appears in the new Hecke algebra

At conductor 53,130 the triple \(121+48\,234\,375=48\,234\,496\) has quality \(1.62599\). The new congruence denominator is \(2^7\cdot315=40\,320\). A control of quality \(1.01712\) at the same conductor has \(2^5\cdot13=416\). Both factors grow. At conductor 2,534, \(7+181^2=2^{15}\) gives a wholly odd denominator \(3^2 5^3=1\,125\), and the adjoint 3- and 5-Selmer groups have orders 9 and 125. The dyadic exponent of the even entry does not select the congruence prime.

There is a uniform restriction on the mechanism. At fixed \(\omega(N)=w\), gluing different Atkin–Lehner signs can supply at most \(w\) binary digits of the Fourier denominator. All further dyadic depth occurs among forms with the Frey signs. Odd-primary congruences occur entirely within those signs. A hypothetical super-quadratic denominator supported essentially at 2 would require at least five degrees of *other* mod-2-congruent forms in that same sign space. The census determines the exact division at 25 triples. The general dyadic-versus-odd allocation remains open.

Qualitative rational abc is equivalent to a bound on the dyadic denominator times the **full odd torsion adjoint Selmer product** on the subfamily with irreducible 3-torsion. A genus-four cover proves that this tests all rational triples. At fixed \(\omega(N)\) a failure \(c\ge N^{1+\delta}\) also forces that product to be at least \(N^{2+\delta-o(1)}\) on the **original curve, including reducible 3**. A one-sided integral trace comparison proves this without assuming the exact Bloch–Kato order at reducible 3. A failure carried essentially by 2 would force a dyadic adjoint torsion Selmer group of the same size on the Frey lattice. The record's adjoint orders at 3, 5 and 7 are 9, 5 and 7. Its order 9 at 3 uses a nonminimal level, a saturated period lattice and two local indices. At \(875+2197=3072\) the residual representation at 3 is reducible, and the new denominator contains \(3^2\).

The reference commit is \(\texttt{46f55d93da197f2d0ad7613498e0fda569d5c4cf}\). The separately supplied Part 1 report has SHA-256 \(\texttt{be4bef5a1572669a133156b2726969a4952ec2fe0592179b8e7548e7788d1156}\). The archive has 346,624 bytes and digest \(\texttt{fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8}\). The verifier checks each of its 41 regular members against the indicated Git blob and working source. These certificates use integer arithmetic, interval estimates and cited paper theorems. [Part 1, §§1, 4–7](astra_w19_z5_high_quality_abc_congruence_anatomy.md) · [Executable verifier](../checks/astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer_check.py)

## 1. Census domain and selection

Write \(R=\operatorname{rad}(abc)\), \(k=v_2(abc)\), \(a+b=c\), \(0<a<b\), and \(\gcd(a,b)=1\). In the signed Frey model with even \(B\) and \(A\equiv3\bmod4\), the minimal invariants for \(k\ge4\) are \(\Delta_F=(abc)^2/256\) and \(c_4=A^2+AB+B^2\). At odd bad primes \(c_4\) is a unit. At 2 the discriminant exponent is \(2k-8\). Thus \(N=R/2\) for \(k=4\), and \(N=R\) for \(k\ge5\). Demanding both \(N=R\) and an even semistable conductor selects \(32\mid abc\). The mutation control \(1+80=81\) has good reduction at 2 and conductor 15. The proposed \(27+4096=4123\) has \(R=N=24738\) and quality \(0.82288\). It does not enter the upper-quality census. [Signed model and minimality](astra_w19_z5_high_quality_abc_congruence_anatomy.md#1-the-family-and-its-integral-realizations)

The search is exhaustive for \(c\le10^9,\ N\le100000,\ c\ge N,\ 32\mid abc,\ 3\le\omega(N)\le6\). A height box is essential to the meaning of “highest” here. Order the three individual radicals \(r\le s\le t\). Then \(r^3\le100000\) and \(rs^2\le100000\). For each coprime squarefree \(r,s\) satisfying these bounds, enumerate every positive integer of exact radical \(r\) or \(s\) through the height bound. For each selected pair \(x,y\), both \(x+y\) and \(|x-y|\) are tested as the third entry. A set removes duplicate presentations. The sieve uses integer comparisons throughout. Disjoint logarithm intervals certify each reported maximum.

| \(\omega(N)\) | Triples in box | Highest-quality triple | \(N\) | \(q\) |
| --- | --- | --- | --- | --- |
| 3 | 13 | \(3+125=128\) | 30 | 1.42657 |
| 4 | 117 | \(343+59049=59392\) | 1218 | 1.54708 |
| 5 | 252 | \(121+255879=256000\) | 4290 | 1.48887 |
| 6 | 86 | \(121+48234375=48234496\) | 53130 | 1.62599 |

The 25 arithmetic rows give 25 distinct minimal Frey models and 22 distinct optimal quotients, including all four quality maxima. Their distinct ratios \(0<a/c<1/2\) also give distinct geometric \(j\)-invariants: each sixfold Legendre parameter orbit meets this interval at most once. Nine designated comparisons use eight identical conductors and one pair, 1218 and 1230, differing by less than 1%. The control at 4290 has \(q=1.05250\). Extra rows distinguish changes of isogeny class and exponent at identical conductor. Row 3 is an additional three-prime stress case. Throughout the search box the only three-prime control with \(1\le q\le1.05\) has conductor 30, so row 3 has no comparable-conductor control in that band. Selection is purposive.

### Other named triples

Six further examples from the question lie inside the search box. They are listed separately from the 25-curve matched census. The same verifier computes their optimal periods, modular degrees, Brandt factors and full Sturm orders. The period multiplier in the table determines the exact area, critical value and height by the formula in §2.

| Primitive triple | N | ω | q | k | log₂(c/N) | m | Fourier old | v₂(new) | odd new | Brandt comp × old × new | A(O)/A(F) | Odd partner degrees |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 32 + 49 = 81 | 42 | 3 | 1.17572 | 5 | 0.948 | 4 | 4 | 0 | 1 | 2 × 2 × 1 | 4 | — |
| 13 + 243 = 256 | 78 | 3 | 1.27279 | 8 | 1.715 | 40 | 40 | 0 | 1 | 8 × 5 × 1 | 2 | — |
| 1 + 512 = 513 | 114 | 3 | 1.31757 | 9 | 2.170 | 60 | 30 | 1 | 1 | 10 × 3 × 2 | 2 | — |
| 1 + 1024 = 1025 | 410 | 3 | 1.15230 | 10 | 1.322 | 288 | 24 | 2 | 3 | 24 × 2 × 6 | 2 | 3 → 2 |
| 81 + 544 = 625 | 510 | 4 | 1.03262 | 5 | 0.293 | 128 | 32 | 2 | 1 | 16 × 4 × 2 | 8 | — |
| 1 + 1215 = 1216 | 570 | 4 | 1.11940 | 6 | 1.093 | 960 | 80 | 2 | 3 | 8 × 10 × 12 | 2 | 3 → 1 |

The remaining fully specified candidates outside the box are \(125+512=637\) with \(N=910,\ q=0.94765\), \(27+4096=4123\) with \(N=24738,\ q=0.82288\), and \(512+2401=2913\) with \(N=40782,\ q=0.75141\). For \(16+16807=16823\) one has \(k=4,\ R=235522,\ N=117761\), so the Frey curve has good reduction at 2. The three other named examples at conductors 30 and 210 occur in the matched table.

## 2. Exact arithmetic and partners

Let \(f\) be the normalized rational Frey newform, \(O\) its optimal elliptic quotient and \(\mathbb T_n\) the image of the integral Hecke algebra in the entire newspace, including \(U_p\). The integer \(r_n\) is the least positive \(t\) for which \(t e_f\in\mathbb T_n\). The subscript denotes the newspace. The full Fourier branch has \(m_f=r_f=u_F r_n\) by the squarefree elliptic case of Agashe–Ribet–Stein. Its component multiplier is one. On the discriminant-two Brandt lattice the three entries multiply to the same \(m_f\). They are \(c_{2,O}^{\rm geom}/g,\ h/g,\ U/h\), respectively, with \(U=b(v,v),\ g=\gcd b(v,X),\ h=\gcd b(v,K)\), \(X\) the degree-zero lattice, \(K\) its saturated new trace kernel, and \(v\) the primitive Frey divisor. The two new denominators can differ, including at 2. For example, row 21 has \(r_n=40320\) and \(U/h=20160\). All dyadic and odd splits in the next-to-last columns refer to the Fourier order. [Agashe–Ribet–Stein, Thm. 2.2](https://wstein.org/papers/ars-congruence/current.pdf) · [Conrad–Stein, §8](https://wstein.org/papers/compgrp/compgrp.pdf)

| ID | Primitive triple | N | ω | q | k | log₂(c/N) | m = r | Fourier old | v₂(new) | odd new | log₂(odd) | Brandt comp × old × new |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | 3 + 125 = 128 | 30 | 3 | 1.42657 | 7 | 2.093 | 2 | 2 | 0 | 1 | 0.000 | 2 × 1 × 1 |
| 2 | 5 + 27 = 32 | 30 | 3 | 1.01898 | 5 | 0.093 | 2 | 2 | 0 | 1 | 0.000 | 2 × 1 × 1 |
| 3 | 7 + 32761 = 32768 | 2534 | 3 | 1.32659 | 15 | 3.693 | 49500 | 44 | 0 | 1125 | 10.136 | 22 × 2 × 1125 |
| 4 | 1 + 2400 = 2401 | 210 | 4 | 1.45567 | 5 | 3.515 | 128 | 64 | 1 | 1 | 0.000 | 16 × 4 × 2 |
| 5 | 5 + 1024 = 1029 | 210 | 4 | 1.29721 | 10 | 2.293 | 96 | 48 | 1 | 1 | 0.000 | 8 × 6 × 2 |
| 6 | 49 + 576 = 625 | 210 | 4 | 1.20397 | 6 | 1.573 | 128 | 64 | 1 | 1 | 0.000 | 16 × 4 × 2 |
| 7 | 81 + 175 = 256 | 210 | 4 | 1.03704 | 8 | 0.286 | 128 | 64 | 1 | 1 | 0.000 | 16 × 4 × 2 |
| 8 | 1 + 224 = 225 | 210 | 4 | 1.01290 | 5 | 0.100 | 32 | 16 | 1 | 1 | 0.000 | 8 × 2 × 2 |
| 9 | 37 + 32768 = 32805 | 1110 | 4 | 1.48291 | 15 | 4.885 | 49280 | 704 | 1 | 35 | 5.129 | 44 × 16 × 70 |
| 10 | 640 + 729 = 1369 | 1110 | 4 | 1.02991 | 7 | 0.303 | 1728 | 144 | 2 | 3 | 1.585 | 24 × 6 × 12 |
| 11 | 343 + 59049 = 59392 | 1218 | 4 | 1.54708 | 11 | 5.608 | 120960 | 1680 | 3 | 9 | 3.170 | 28 × 60 × 72 |
| 12 | 81 + 1600 = 1681 | 1230 | 4 | 1.04391 | 6 | 0.451 | 1536 | 128 | 2 | 3 | 1.585 | 16 × 8 × 12 |
| 13 | 121 + 12167 = 12288 | 1518 | 4 | 1.28549 | 12 | 3.017 | 23040 | 384 | 2 | 15 | 3.907 | 32 × 12 × 60 |
| 14 | 256 + 1331 = 1587 | 1518 | 4 | 1.00607 | 8 | 0.064 | 5760 | 192 | 1 | 15 | 3.907 | 16 × 12 × 30 |
| 15 | 7168 + 78125 = 85293 | 2730 | 5 | 1.43501 | 10 | 4.965 | 430080 | 5376 | 4 | 5 | 2.322 | 24 × 448 × 40 |
| 16 | 1 + 4095 = 4096 | 2730 | 5 | 1.05128 | 12 | 0.585 | 8192 | 256 | 5 | 1 | 0.000 | 32 × 64 × 4 |
| 17 | 875 + 2197 = 3072 | 2730 | 5 | 1.01492 | 10 | 0.170 | 6912 | 96 | 3 | 9 | 3.170 | 8 × 24 × 36 |
| 18 | 121 + 255879 = 256000 | 4290 | 5 | 1.48887 | 11 | 5.899 | 1161216 | 6048 | 6 | 3 | 1.585 | 28 × 432 × 96 |
| 19 | 507 + 32768 = 33275 | 4290 | 5 | 1.24492 | 15 | 2.955 | 168960 | 2112 | 4 | 5 | 2.322 | 44 × 96 × 40 |
| 20 | 64 + 6591 = 6655 | 4290 | 5 | 1.05250 | 6 | 0.633 | 13824 | 864 | 4 | 1 | 0.000 | 24 × 72 × 8 |
| 21 | 121 + 48234375 = 48234496 | 53130 | 6 | 1.62599 | 21 | 9.826 | 1579253760 | 39168 | 7 | 315 | 8.299 | 68 × 1152 × 20160 |
| 22 | 15625 + 48384 = 64009 | 53130 | 6 | 1.01712 | 8 | 0.269 | 3833856 | 9216 | 5 | 13 | 3.700 | 32 × 576 × 208 |
| 23 | 33 + 2000000 = 2000033 | 39270 | 6 | 1.37156 | 7 | 5.670 | 18579456 | 10368 | 8 | 7 | 2.807 | 36 × 576 × 896 |
| 24 | 32768 + 859375 = 892143 | 39270 | 6 | 1.29525 | 15 | 4.506 | 61501440 | 29568 | 5 | 65 | 6.022 | 44 × 1344 × 1040 |
| 25 | 7168 + 46875 = 54043 | 39270 | 6 | 1.03019 | 10 | 0.461 | 1327104 | 1152 | 7 | 9 | 3.170 | 8 × 288 × 576 |

The two real logarithm columns have exact values \(\log_2((a+b)/N)\) and \(\log_2(d)\), where \(d\) is the displayed odd integer. Only their decimal renderings are rounded. Quality uses the same height and radical.

**Transfer between the two integral lattices.** Write \(r_B=U/h\). The integral new Hecke order acts on the saturated Brandt new lattice, including the signed bad-prime involutions. By Jacquet–Langlands the Frey idempotent has the same rational action there. Consequently \(r_B\mid r_n\). Equating the two factorizations of \(m_f\) shows, for *any* set of primes \(P\), with \([x]_P=\prod_{\ell\in P}[x]_\ell\),
\[
  1\le [r_n/r_B]_P\le r_n/r_B
       =\frac{(c_{2,O}^{\rm geom}/g)(h/g)}{u_F}\le c^{o(1)}.
\]
The last estimate is Part 1's component and collective old bound. Thus the Fourier and Brandt primary logarithms divided by \(\log c\) differ by \(o(1)\) uniformly, including for the singleton \(\{2\}\) and its complement. In these 25 rows the full quotient \(r_n/r_B\) is 1 in fourteen rows, 2 in ten and 8 in one. In particular the computed odd parts agree on *every* row. A nonunit quotient at an odd prime on other levels is compatible with the general divisibility proof. [Part 1, §§2, 4–5](astra_w19_z5_high_quality_abc_congruence_anatomy.md)

### Same-level odd congruences

| ID | Target orbit | Odd prime → other orbit(degree) |
| --- | --- | --- |
| 3 | 2534/2 | 3 → 3(1), 4(1) · 5 → 1(1), 5(2), 6(10) |
| 9 | 1110/12 | 5 → 11(1) · 7 → 10(1) |
| 10 | 1110/5 | 3 → 4(1) |
| 11 | 1218/9 | 3 → 6(1), 7(1), 8(1) |
| 12 | 1230/5 | 3 → 4(1) |
| 13 | 1518/9 | 3 → 10(1) · 5 → 11(1) |
| 14 | 1518/15 | 3 → 16(1) · 5 → 17(1) |
| 15 | 2730/31 | 5 → 30(1) |
| 17 | 2730/34 | 3 → 33(1), 35(1) |
| 18 | 4290/8 | 3 → 10(2) |
| 19 | 4290/27 | 5 → 26(1) |
| 21 | 53130/21 | 3 → 23(1), 26(6) · 5 → 20(1) · 7 → 25(2) |
| 22 | 53130/77 | 13 → 78(7) |
| 23 | 39270/51 | 7 → 54(10) |
| 24 | 39270/38 | 5 → 37(1) · 13 → 39(8) |
| 25 | 39270/138 | 3 → 140(1), 142(5) |

For each prime the list exhausts the other primitive level-\(N\) Galois orbits that share the residual Hecke character, including its bad-prime values. An absent census ID has odd new denominator 1. Orbit labels are local to a level. The verifier iterates sign words on the ascending level primes, with \(+\) preceding \(-\), and factors an explicitly separating integral Hecke pencil in each sign space. The number in parentheses is the characteristic-zero field degree. Testing the two-orbit denominator at the prime ensures that all the Fourier coefficients agree at a common prime of the partner order. Multiple partners can contribute to an integral index, so the exponents need the full lattice calculation. For instance, the \(5^3\) of row 3 has partners of degrees 1, 2 and 10.

### Matched changes

| High / control ID | Conductors | Excess ratio (c/N) | Change in v₂ | Odd-part ratio | New-order ratio |
| --- | --- | --- | --- | --- | --- |
| 1 / 2 | 30 / 30 | 4 | +0 | 1 | 1 |
| 4 / 8 | 210 / 210 | 2401/225 | +0 | 1 | 1 |
| 9 / 10 | 1110 / 1110 | 32805/1369 | -1 | 35/3 | 35/6 |
| 11 / 12 | 1218 / 1230 | 10240/287 | +1 | 3 | 6 |
| 13 / 14 | 1518 / 1518 | 4096/529 | +1 | 1 | 2 |
| 15 / 17 | 2730 / 2730 | 28431/1024 | +1 | 5/9 | 10/9 |
| 18 / 20 | 4290 / 4290 | 51200/1331 | +2 | 3 | 12 |
| 21 / 22 | 53130 / 53130 | 2097152/2783 | +2 | 315/13 | 1260/13 |
| 23 / 25 | 39270 / 39270 | 117649/3179 | +1 | 7/9 | 14/9 |

The dyadic exponent rises in six comparisons, falls in one and stays equal in two. The odd part rises in four, falls in two and stays equal in three. In seven pairs the full new denominator rises. It stays equal in two. These are paired counts on the prescribed rows, without a sampling model or a population significance claim.

- At \(N=210\), \(1+2400=7^4\) has \(k=5\), while \(5+2^{10}=1029\) has \(k=10\). All five triples there have \(r_n=2\). Rows 4, 6 and 7 have the same optimal model and modular degree 128.
- At \(N=1110\), replacing \(640+729=1369\) by \(37+2^{15}=32805\) increases \(k\) from 7 to 15, decreases \(v_2(r_n)\) from 2 to 1 and increases the odd part from 3 to \(5\cdot7\). Both new partners of the high row are rational.
- At \(N=2730\), rows 15 and 17 both have \(k=10\), hence the identical Frey order \(v_2(\Delta_F)=12\). The higher-quality row has \((v_2(r_n),r_n^{\rm odd})=(4,5)\), while the control has \((3,9)\). The same even discriminant exponent at the same conductor therefore permits different dyadic depths. Another row there, \(1+4095=2^{12}\), has purely dyadic denominator 32.
- At \(N=39270\), \(33+2^7 5^6=17\cdot7^6\) gives \(2^8\cdot7\), while \(2^{15}+11\cdot5^7=892143\) gives \(2^5\cdot65\). The first has the higher quality and smaller \(k\). Its full new denominator also falls from 2080 to 1792 as quality increases between these two rows. The common low-quality control gives \(2^7\cdot9\). All three outputs \(c\) are odd, so \(v_2(c)=0\) throughout. At \(N=53130\) the ratio of the two excesses exceeds 753. The dyadic factor grows fourfold and the odd factor grows by \(315/13\). Both inputs contain large odd powers as well as a dyadic power, so the labels “odd-driven” and “2-driven” refer to the explicit factorizations rather than a causal model.

### Periods, critical values and fixed-ground heights

For each row put \(x=a/c\) and \(F_0=16K(x)K(1-x)/c\), with the Legendre **parameter** \(x\). The rational number \(t\) in column two gives the following exact values, including all transcendental quantities.
\[
   A(O)=tF_0,\qquad L(1,\operatorname{Sym}^2 f)=2\pi m_f\,tF_0/N,\qquad
   H_{12}(O)/12=-\tfrac12\log(tF_0).
\]
Here \(t=(\psi^*\omega_O/\omega_F)^2/\deg\psi\) for the optimal isogeny from \(F\). The denominator of the isogeny and its differential need separate accounting. The minimal frame gives \(J_O=\gcd(|\Delta_O|,|c_4(O)|^3)=1\), the Manin constant is one, and the product over \(p^2\mid N\) is empty. At \(p\parallel N\) the primitive Euler factor at unitary 1 is \((1-p^{-2})^{-1}\), already present in \(L\). The level-index factors \(1+1/p\) cancel in Rankin unfolding. The archimedean metric is \(i\omega\wedge\bar\omega/2\). Thus \(H_{12}=-6\log A\) exactly. Every decimal \(L\)-value also comes from a separate symmetric-square functional-equation evaluation. [Squarefree Manin constant](https://arxiv.org/abs/1703.02951) · [Part 1, §6, Euler normalization](astra_w19_z5_high_quality_abc_congruence_anatomy.md#6-an-exact-modular-degree-and-twelfth-power-height-identity) · [Fixed-ground twelfth power](astra_w19_global_e6_faltings_and_nonlinear_artin.md)

| ID | A(O)/A(F) | A(O) | L(1, Sym²) | H₁₂(O)/12 | 2-part in sign space | dyadic sign factor |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 6 | 3.882870421038 | 1.62645295861 | -0.6782873396776 | 1 | 1 |
| 2 | 2 | 3.882870421038 | 1.62645295861 | -0.6782873396776 | 1 | 1 |
| 3 | 2 | 0.008609450655536 | 1.056705329975 | 2.377447382826 | 1 | 1 |
| 4 | 8 | 0.4420774829167 | 1.693046701895 | 0.4081350557757 | 1 | 2 |
| 5 | 6 | 0.5947445086785 | 1.708292552436 | 0.2598116814164 | 1 | 2 |
| 6 | 4 | 0.4420774829167 | 1.693046701895 | 0.4081350557757 | 1 | 2 |
| 7 | 2 | 0.4420774829167 | 1.693046701895 | 0.4081350557757 | 1 | 2 |
| 8 | 4 | 1.832949985213 | 1.75493553004 | -0.3029633413658 | 1 | 2 |
| 9 | 2 | 0.007327864570247 | 2.044113578125 | 2.458035566458 | 1 | 2 |
| 10 | 4 | 0.1608402400754 | 1.573241305808 | 0.9136718521596 | 1 | 4 |
| 11 | 2 | 0.003362845960231 | 2.098366443572 | 2.847483825773 | 4 | 2 |
| 12 | 4 | 0.1771632936423 | 1.39007975472 | 0.8653417043787 | 1 | 4 |
| 13 | 2 | 0.01518611824626 | 1.448229363422 | 2.093686770845 | 1 | 4 |
| 14 | 2 | 0.07792334880605 | 1.857796706293 | 1.27601482154 | 1 | 2 |
| 15 | 2 | 0.001602315625188 | 1.586041461153 | 3.218152715137 | 2 | 8 |
| 16 | 2 | 0.06805712436842 | 1.283159843088 | 1.343703931111 | 8 | 4 |
| 17 | 6 | 0.1118108010459 | 1.778708210171 | 1.095473556249 | 2 | 4 |
| 18 | 2 | 0.001024155288948 | 1.741812486309 | 3.44194355725 | 16 | 4 |
| 19 | 2 | 0.00528899690345 | 1.308819599103 | 2.621063336184 | 1 | 16 |
| 20 | 6 | 0.0843811991346 | 1.708448902424 | 1.236205330632 | 1 | 16 |
| 21 | 2 | 8.164071672834e-6 | 1.524750487103 | 5.857883766962 | 16 | 8 |
| 22 | 4 | 0.003645974755325 | 1.653063384898 | 2.807065763343 | 4 | 8 |
| 23 | 6 | 0.0005196684372565 | 1.544821485871 | 3.781159785208 | 16 | 16 |
| 24 | 2 | 0.0001738801386609 | 1.711016625306 | 4.328572177196 | 4 | 8 |
| 25 | 6 | 0.007070040975786 | 1.501225234943 | 2.475944501682 | 8 | 16 |

## 3. What the sign operators prove about dyadic depth

Let \(W\) be the commuting involutions on the newspace given by the signed bad-prime operators \(U_p\). Using classical \(W_p=-U_p\) changes the character notation only. Write \(s\) for the Frey sign character, \(r_{n,s}\) for the denominator in the integral image on that one sign space, and \(w=\omega(N)\). Restriction gives \(r_{n,s}\mid r_n\). Conversely the product \(\prod_{p\mid N}(1+s_pW_p)\) acts by \(2^w\) on that space and zero on every other sign space, with the operator signs and \(s_p\) taken in the same convention. Lifting \(r_{n,s}e_f\) to the full new order and multiplying by this product proves
\[
 \boxed{r_{n,s}\mid r_n\mid 2^w r_{n,s}.}
\]
One may replace \(w\) by the rank of the involution group acting on the space. For odd \(\ell\) the character idempotents are integral by division by \(2^w\). At 2 the two last columns of the period table separately give the dyadic part inside \(s\) and the further index across signs. The record and its control both have cross-sign factor 8. Their increase from \(2^5\) to \(2^7\) takes place *within* the sign space.

Full rational \(F[2]\) makes the residual action on the Frey lattice trivial. In particular every odd good \(p\) has \(a_p(f)\equiv1+p\bmod 4\), by point counting, and the sign eigenvalues coincide modulo 2. An optimal curve reached by an even isogeny can have a different integral 2-adic lattice. Its traces still give the same residual pseudorepresentation. Trivial residual traces in the cuspidal newspace allow several integral branches and deeper collective congruences. Counting rational 2-torsion or counting sign choices does not compute the length of that order. Mazur's Eisenstein methods distinguish residual support, Ribet level lowering concerns the disappearance of bad primes under its hypotheses, and the squarefree multiplicity and modular-degree results identify the *full* congruence exponent. None supplies the required uniform depth of the primitive sign space. [Ribet](https://doi.org/10.1007/BF01231195) · [Mazur, Eisenstein ideal](https://doi.org/10.1007/bf02684339) · [Emerton, optimal quotients](https://doi.org/10.1007/s00208-003-0449-2) · [Agashe–Ribet–Stein](https://wstein.org/papers/ars-congruence/current.pdf)

**A degree bound for the same-sign obstruction.** Set \(B=\lfloor N\prod_{p\mid N}(1+1/p)/6\rfloor\), the ordinary weight-two Sturm bound. Let \(D_{s,2}\) be the sum of the characteristic-zero field degrees of the other same-sign orbits sharing a maximal ideal with \(f\) in residue characteristic 2. Then
\[
 v_2(r_n)\le w+\lfloor D_{s,2}\log_2(4\sqrt B)\rfloor,\qquad
 D_{s,2}\le\dim S^{\rm new}_{2,s}-1.
\]
For each such orbit \(g\), Sturm and the Hecke prime-power recurrences give a prime \(p\le B\) with \(a_p(g)\ne a_p(f)\). In a fixed sign space that prime is good. Since \(a_p(f)\in\mathbb Z\), its equality with *one* conjugate of \(a_p(g)\) would imply equality with all. The characteristic polynomial of \(a_p(g)\) on its field, applied to \(T_p\), kills \(g\) and has nonzero integral \(f\)-value of size at most \((4\sqrt B)^{[K_g:\mathbb Q]}\) by the weight-two Weil bounds. An orbit with disjoint residual support has an annihilator with 2-unit \(f\)-value, by localization in the finite Hecke order. Multiplying the annihilators and applying the sign comparison proves the bound. The same argument at an odd prime needs no \(w\) term. For a single rational partner the depth of its individual good-prime congruence is at most \(\lfloor\log_2(4\sqrt B)\rfloor\). The collective lattice can have larger depth.

At fixed \(w\), \(B\ll_w N\). Along a putative family with \(c\ge N^{1+\delta}\) and \(r_n^{\rm odd}=N^{o(1)}\), Part 1 gives \(2^{v_2(r_n)}\ge N^{2+\delta-o(1)}\). Hence \(D_{s,2}\ge4+2\delta-o(1)\), in particular at least five eventually. Cross-sign gluing alone and same-sign support of degree at most four are rigorously excluded mechanisms. The available dimension can grow with \(N\). This bound neither constructs a purely dyadic violating family nor forces an odd excess without controlling that dimension or its integral congruences. The exact-\(N\) pair at 2730 excludes a formula for the depth in terms of \(N\) and \(v_2(\Delta_F)\) alone. It does not refute the existence of an upper bound depending only on \(w\).

**A limit of parity arguments.** Fix every bad sign and take the rational group algebra of \(G=(\mathbb Z/2)^d\), with involutions \(g_1,\ldots,g_d\). In one sign space let the integral order be \(\mathbb Z[2g_1,\ldots,2g_d]\). Give each generator an infinite disjoint set of good primes \(p\equiv1\bmod4\) at which \(T_p=2g_i\). At other odd good primes assign scalar 2 or 0 according as \(p\equiv1\) or \(3\bmod4\). Extend multiplicatively and by the weight-two Hecke recurrences. Every trace passes the full-2-torsion congruence modulo 4, the good-prime Weil bound holds, and every pair of distinct characters has exact congruence modulus 4. Yet the primitive projector onto the trivial character has denominator \(4^d\), entirely dyadic: its coefficients in the integral basis \(2^{|I|}g_I\) are \(2^{-d-|I|}\), one for each subset \(I\). The basis follows by reducing each exponent with \(g_i^2=1\). This produces arbitrarily large **collective** depth while keeping pairwise depth and the number of bad signs fixed. It is an order with specified Hecke recurrences, without a modular-curve or Galois realization. It excludes an upper bound based only on those structural inputs and leaves open the growth rate relative to a genuine conductor.

| N | Galois orbits over Q | New dimension | Max v₂, orbit idempotents | Max v₂, rational eigenforms |
| --- | --- | --- | --- | --- |
| 30 | 1 | 1 | 0 | 0 |
| 210 | 5 | 5 | 1 | 1 |
| 1110 | 19 | 25 | 3 | 3 |
| 1218 | 18 | 29 | 3 | 3 |
| 1230 | 17 | 25 | 3 | 3 |
| 1518 | 25 | 33 | 4 | 4 |
| 2534 | 20 | 89 | 4 | 4 |
| 2730 | 38 | 47 | 5 | 5 |
| 4290 | 47 | 79 | 6 | 6 |
| 39270 | 164 | 641 | 10 | 10 |
| 53130 | 151 | 881 | 10 | 10 |

Here the first maximum runs over all rational spectral projectors onto entire Galois orbits. The second runs only over rational normalized eigenforms. Individual embeddings of a nonrational field require a choice of coefficient ring and prime ideal. For any fixed level in this model, let \(d(C)\) be the gcd of the full-row-rank minors of the integral Fourier matrix of §6 and \(b_i\) the first-coefficient target on orbit \(i\). The exact maximum on any specified set \(I\) of orbits is \(v_2(d(C))-\min_{i\in I}v_2(d([C\mid b_i]))\), by the index formula for adjoining one column. At each displayed level a rational orbit already attains the first maximum. The fixed-level computation in §6 works without a rationality assumption on the orbit projector. No inference about an unbounded sequence of levels comes from these maxima.

## 4. A torsion Selmer order and its local factors

Use the **optimal** elliptic curve \(O\) for the integral lattice. Away from primes dividing the isogeny degree the original Frey lattice gives the same answer. At 3 a 3-isogeny can change integral lattices. For odd \(\ell\), write
\[
 T_\ell=\operatorname{ad}^0 T_\ell O,\qquad V_\ell=T_\ell\otimes\mathbb Q_\ell,\qquad
 W_\ell=V_\ell/T_\ell,\qquad S_\ell=\#H^1_f(\mathbb Q,W_\ell).
\]
On the right of the first definition \(T_\ell O\) denotes the elliptic Tate module. The trace pairing and Weil pairing identify \(T_\ell(1)\) with \(\operatorname{Sym}^2 T_\ell O\) at odd primes. The torsion local condition is the image of \(H^1_f(\mathbb Q_p,V_\ell)\). Away from \(\ell\) the vector-space condition is unramified, at \(\ell\) it is the kernel of extension to \(B_{\rm cris}\), and at the real place it contributes no odd factor. At a multiplicative place the torsion unramified group can be larger than this image.

There is an important literal distinction in the question. \(H^1_f(\mathbb Q,\operatorname{ad}^0\rho_{O,\ell})\) with **vector-space** coefficients vanishes for these curves at every prime. Multiplicative reduction gives a nonintegral \(j\), hence excludes CM. Newton–Thorne's Theorem B(2) applies to \(O/\mathbb Q\); the trace-zero representation is a direct summand over \(\mathbb Q_\ell\). The associated torsion Selmer group is finite by the usual lattice exact sequence and cofiniteness. Poitou–Tate duality identifies the orders of the two dual finite Sha groups. In the critical symmetric-square normalization this computes the order using the adjoint torsion Selmer group. Almost all \(S_\ell=1\) by the good-prime formula below. The product with vector-space coefficients would lose the entire phenomenon. [Newton–Thorne, Thm. B](https://arxiv.org/abs/1912.11265) · [Diamond–Flach–Guo, §§2.1, 2.4, eq. (56)](https://www.numdam.org/item/ASENS_2004_4_37_5_663_0.pdf)

Put \(n_p=v_p(\Delta_O)=-v_p(j_O)>0\) for \(p\mid N\), and denote the \(\ell\)-part of a positive rational \(x\) by \([x]_\ell=\ell^{v_\ell(x)}\). Write
\[
 h_\ell=\#H^0(\mathbb Q,W_\ell)\,\#H^0(\mathbb Q,W_\ell(1)),\qquad
 B_\ell=[N]_\ell\prod_{p\le\infty}C_{p,\ell}.
\]
Here \(C_{p,\ell}\) is the \(\ell\)-part of the critical **symmetric-square** Tamagawa factor in the Néron de Rham frame. With \(\Omega=\int_{O(\mathbb C)}\omega\wedge\bar\omega\) one has \(\pi i\Omega=2\pi A(O)\). Dummigan's equation (2), duality and the area identity therefore give, at every odd prime where the integral Tamagawa number conjecture applies,
\[
 \boxed{[m_f]_\ell=S_\ell B_\ell/h_\ell,\qquad
        [r_n]_\ell=\frac{S_\ell B_\ell}{h_\ell[u_F]_\ell}.}                 \tag{1}
\]
The \(N\) in \(B_\ell\) converts the primitive critical value over the period into the modular degree. All Euler factors refer to the primitive \(L\)-function. If \(S_\ell\), local factors and invariants are formed on the original Frey lattice \(F\), multiply the right side of the first equality in (1) by \([A(F)/A(O)]_\ell\), the reciprocal of the tabulated period ratio at \(\ell\). This follows directly from \(m_f A(O)=NL/(2\pi)\) and the Néron-period version of the Tamagawa formula on \(F\). At \(\ell\ge5\) this multiplier is one. The Fourier \(u_F\) here removes the actual collective old index. If reporting the toric new denominator instead, divide \([m_f]_\ell\) by \([({c_{2,O}^{\rm geom}}/{g})(h/g)]_\ell\). [Dummigan, §§2–3, eq. (2)](https://doi.org/10.4310/mrl.2003.v10.n6.a3) · [Part 1, §§1, 6](astra_w19_z5_high_quality_abc_congruence_anatomy.md)

**The local numbers.** At \(p\ne\ell\) of good reduction \(C_{p,\ell}=1\), and \(C_{\infty,\ell}=1\) for odd \(\ell\). At multiplicative \(p\ne\ell\), pass to the split Tate model by an unramified quadratic twist if necessary. Its symmetric square is unchanged. Let \(m=\ell^{v_\ell(n_p)}\), and let \(u\) be the Frobenius Kummer coordinate of the Tate parameter after a tame inertia generator has coordinate \(n_p\). Then
\[
 C_{p,\ell}=m\,\gcd(m,p-1,u),\qquad m\mid C_{p,\ell}\mid m^2.          \tag{2}
\]
Indeed, on \(\operatorname{Sym}^2\) of the Tate basis \(x,y\), inertia sends \(y\) to \(y+n_px\). In the divisible module the inertia invariants consist of the whole \(x^2\)-line and \(m\)-torsion in \(xy,y^2\), since 2 is a unit. Frobenius acts by \(p^2\) on that line and by \(\bigl(\begin{smallmatrix}p&2u\\0&1\end{smallmatrix}\bigr)\) on the two finite coordinates. The kernel there has cardinality \(m\gcd(m,p-1,2u)\). The surjection \(p^2-1\) on the divisible line gives an additional \([p^2-1]_\ell\), canceled by \(|1-p^{-2}|_\ell\) in the local Tamagawa formula. Changing a lift of Frobenius or the Tate basis does not change the gcd. In residue-field terms its second factor is the largest \(d\mid\gcd(m,p-1)\) for which the unit part of \(q_{\rm Tate}\) is a \(d\)-th power modulo \(p\). Since \(q_{\rm Tate}=j^{-1}+O(j^{-2})\), the test unit is \((\Delta_O/p^{n_p})c_4(O)^{-3}\bmod p\). This also explains why an elliptic rational component count at a nonsplit prime would give the wrong local object. [Dummigan, Lemma 3.1 and §5](https://doi.org/10.4310/mrl.2003.v10.n6.a3)

For the diagonal \(p=\ell\ge5\), \(C_{\ell,\ell}=1\) at good reduction. At multiplicative reduction it is \(\ell^{v_\ell(n_\ell)-1}\), for either split sign. This uses the dual-critical-point computation of Dummigan, Theorem 5.1 and Proposition 7.1. The exponent \(-1\) is canceled by \([N]_\ell\). For the diagonal 3 the exact definition used in (1) is the exponential-lattice measure
\[
 C_{3,3}=\mu_{\omega,\eta}\bigl(H^1_f(\mathbb Q_3,T_3(1))\bigr)
                     \,|P_3(3^{-2})|_3 .
\]
The lattice on the de Rham quotient is \(\operatorname{Sym}^2\langle\omega,\eta\rangle/\mathrm{Fil}^2\), with \(\eta\bmod\mathrm{Fil}^1\) Serre-dual to \(\omega\). The measure includes torsion. \(P_p(X)=(1-\alpha_p^2X)(1-pX)(1-\beta_p^2X)\) at good \(p\); \(P_p(X)=1-X\) at \(p\parallel N\). This definition fixes the normalization for the following separate calculation at 3. [Dummigan, §§3–5, 7](https://doi.org/10.4310/mrl.2003.v10.n6.a3)

**The diagonal at 3.** In this family
\[
 [N]_3 C_{3,3}=
 \begin{cases}1&3\nmid N,\\ 3^{v_3(n_3)}&3\mid N.\end{cases}                     \tag{2a}
\]
For good reduction, injection of the rational Frey 2-torsion into \(F(\mathbb F_3)\) and the Hasse bound force \(\#F(\mathbb F_3)=4\), so \(a_3(O)=a_3(F)=0\). The curve is supersingular. Over \(\mathbb F_9\) the two tame inertia characters of the covariant 3-torsion are \(\psi,\psi^3\), where \(\psi\) has order eight. On determinant-one inertia they are still distinct, and a Frobenius lift adjusted by inertia to have determinant one interchanges them. Thus restriction to \(G_{\mathbb Q_3(\mu_3)}\), hence to \(G_{\mathbb Q(\sqrt{-3})}\), is absolutely irreducible. Both global invariant groups in \(h_3\) vanish since their restrictions there are trace-zero elements of a scalar centralizer. DFG Proposition 2.16 and Lemma 2.17 apply at the boundary \(\ell=k+1=3,\ a_3=0\). In the elliptic good-reduction de Rham lattice the line of regular differentials and its Serre-dual quotient are generated by \(\omega,\bar\eta\). The trace and Weil pairings identify the twisted trace-zero lattice with the symmetric square integrally at 3 since 2 is a unit. Thus their unit Tamagawa ideal in the determinant of the Hodge quotient gives \(C_{3,3}=1\) in this frame. Equivalently apply their short crystalline extension calculation to the Dieudonné lattice of the elliptic curve and its twist. [DFG, proof of Lemma 2.5, Proposition 2.16, Lemma 2.17 and equations (66)–(67)](https://www.numdam.org/item/ASENS_2004_4_37_5_663_0.pdf)

For multiplicative reduction we prove the integral normalization on the one Hodge quotient needed at the *dual* critical point. Work first on the split Tate curve \(O_q=\mathbb G_m^{\rm an}/q^{\mathbb Z}\) over \(\mathbb Q_3\). Put \(T'=T_3 O_q\) and \(M'= \mathbb Z_3\omega+\mathbb Z_3\eta\subset H^1_{\rm dR}(O_q)\). The quotient \(T'\to\mathbb Z_3\) given by the exponent of \(q^{1/3^j}\) on \(3^j\)-torsion is a class \(\lambda\in H^1_{\rm et}(O_{\bar{\mathbb Q}_3},\mathbb Z_3)\). Under the Weil pairing this is the primitive toric vector in \(T'(-1)\), up to sign. We need its image in \(M'/\mathrm{Fil}^1 M'\). The following argument computes that image without an integral comparison assumption on the full symmetric square.

1. On an admissible cover by images of annuli lifting to \(\mathbb G_m^{\rm an}\), the lifts of the uniformization coordinate differ on overlaps by \(q^{n_{ij}}\), with locally constant integers \(n_{ij}\). Reduction of this cocycle modulo \(3^j\) describes \(O_{q^{3^j}}\to O_q\), so it represents \(\lambda\) up to the choice of deck generator. In the rational de Rham comparison, the same constants, with zero one-form components, give the de Rham class. Indeed the comparison uses the inclusion of constants into the de Rham period resolution. Both Čech representatives map to the identical scalar cocycle there. Projection to \(H^1(O_q,\mathcal O)\) consequently gives the coherent class of \(n_{ij}\). [Scholze, Theorem 1.6, Corollary 6.13 and proof of Theorem 8.4](https://arxiv.org/abs/1205.3463)
2. The line bundle with constant deck multiplier \(\alpha\) represents \([\alpha]-[1]\), up to the dual convention. Indeed \(\theta(z)=(1-z)\prod_{j\ge1}(1-q^jz)(1-q^j/z)\) satisfies \(\theta(qz)=-z^{-1}\theta(z)\), and \(\theta(z/\alpha)/\theta(z)\) has precisely this divisor and multiplier. Differentiating its transition functions \(\alpha^{n_{ij}}\) at \(\alpha=1\) gives \(n_{ij}\). The resulting map into \(\operatorname{Lie}(\operatorname{Pic}^0 O_q)=H^1(O_q,\mathcal O)\) is the derivative of the Tate uniformization followed by the principal polarization. The minimal invariant differential pulls back to \(dz/z\), and the principal polarization induces an isomorphism of Néron models. Thus this derivative generates the lattice Serre-dual to \(\omega\), exactly \(M'/\mathrm{Fil}^1 M'\). [Tate uniformization, Silverman, *Advanced Topics*, Ch. V](https://doi.org/10.1007/978-1-4612-0851-8)
3. The inclusion \(T'\to\operatorname{Sym}^2T'(-1)\) is multiplication by the toric vector. On the dual-critical exponential quotients it acts as multiplication by \(\bar\lambda\) from \(M'/\mathrm{Fil}^1 M'\) into \(\operatorname{Sym}^2(M'/\mathrm{Fil}^1 M')\). Step 2 proves this is an isomorphism of the two rank-one lattices. Dummigan's Proposition 5.3, explicitly valid for \(p\ge3\), gives the isomorphism on the integral \(H^1_f\) groups, including torsion. The exponential is functorial and both Euler multipliers here are \(|1-3^{-1}|_3\). The dual-critical Tamagawa number therefore has the 3-part of the split Tate curve's component order \(n_3\). Proposition 7.1 subtracts one from the valuation on passage to the critical value used in (1). For nonsplit multiplicative reduction the unramified quadratic twist leaves the symmetric square and its Néron determinant lattice unchanged up to a 3-unit. This proves (2a). The calculation is local and supplies no global Selmer comparison at a bad 3. [Dummigan, equations (5)–(8), Propositions 5.3, 6.10 and 7.1](https://doi.org/10.4310/mrl.2003.v10.n6.a3)

**The irreducible odd-prime theorem.** Put \(G(O)=\{\ell\text{ odd prime}: O[\ell]\text{ is irreducible over }\mathbb F_\ell\}\). Equation (1) holds for every \(\ell\in G(O)\), with \(h_\ell=1\). Full rational Frey 2-torsion and the rational cyclic isogeny classification exclude a rational \(\ell\)-isogeny for \(\ell\ge5\). The Frey-to-optimal degree has prime divisors only 2 and 3. Thus \(G(O)\) contains every prime \(\ell\ge5\). At good \(\ell\ge5\) use the elliptic weight-two specialization of Diamond–Flach–Guo. At good 3 the inertia calculation in (2a) proves their quadratic-restriction hypothesis. At a bad \(\ell\), DDT Theorem 3.53 directly evaluates a minimal deformation Selmer group when \(\ell\nmid\prod n_p\). Dummigan Proposition 8.2 proves the corresponding finite comparison for \(\ell\ge5\) in that range. The following argument handles nonminimal bad primes as well, including 3. [DFG, §0.2 and Theorems 0.1–0.2](https://www.numdam.org/item/ASENS_2004_4_37_5_663_0.pdf) · [Dummigan, §8](https://doi.org/10.4310/mrl.2003.v10.n6.a3) · [Part 1, §4, isogeny argument](astra_w19_z5_high_quality_abc_congruence_anatomy.md#4-components-optimal-isogenies-and-the-odd-prime-classification)

**Nonminimal comparison for multiplicative \(\ell\in G(O)\).** Write \(D=\{p\mid N:p\ne\ell,\ \ell\mid n_p\}\), \(P=\prod_{p\in D}p\), and take \(\Sigma=D\), adjoining \(\ell\) precisely if \(\ell\mid n_\ell\). At \(p\ne\ell\) the Tate representation is residually unramified exactly at the selected bad primes. At \(\ell\) it is ordinary and its residual representation is finite flat precisely when \(\ell\mid n_\ell\), by the Kummer valuation criterion. Hence \(\Sigma\subset\Sigma_{\bar\rho}\) in DDT Definition 3.25. The residual representation is modular, irreducible with cyclotomic determinant, semistable at \(\ell\), and its inertia elsewhere has order dividing \(\ell\). These are exactly the hypotheses of DDT §3.3. Lemma 3.24 gives absolute irreducibility on the indicated quadratic restriction. In particular \(h_3=1\) for irreducible 3: the cyclotomic character is trivial on that restriction and both trace-zero centralizers vanish. The following four comparisons determine the strict Selmer order.

1. **Period at the level \(N_\Sigma=NP\).** By DDT (4.2.1) and Lemma 4.6 the normalized form here is \(g=\prod_{p\in D}(1-a_p V_p)f\), where \(V_pf(z)=f(pz)\). There is no extra \(\ell\)-stabilization of the differential since \(\ell\parallel N\) already. For \(d\mid P\) let \(\alpha_d:X_0(NP)\to X_0(N)\) send \(z\) to \(dz\). Compose the Jacobian pushforwards with the optimal map \(\pi_f\), using integer coefficients \((P/d)(-1)^{\omega(d)}a_d\). The resulting \(b:J_0(NP)\to O\) satisfies \(b^*\omega_O=P c_\pi\,\omega_g\), with \(c_\pi=1\). The first Fourier coefficient is an \(\ell\)-unit. Consequently \(b(T_\ell J_0(NP))=T_\ell O\). Indeed, a proper image would reduce to zero modulo \(\ell\) by irreducibility and Nakayama. Then \(b\) would kill all \(J_0(NP)[\ell]\) and factor as \([\ell]b'\) over \(\mathbb Q\). The Néron-model pullback \(b'^*\omega_O\) has integral Fourier expansion at infinity, contradicting its leading coefficient \(P c_\pi/\ell\). Here \(\ell^2\nmid NP\); equivalently one can apply the Néron mapping property on the smooth neighborhood of the Tate cusp with parameter \(q\). Dualizing the surjection gives a saturated rank-two cohomology image. Rationally this is the eigenplane of \(g,\bar g\) of DDT §4.4, so it is their entire integral eigenlattice at \(\ell\). In their basis \((\omega_g,\bar\omega_g)=(x,y)A\), \(\det A/\Omega_O\) is an \(\ell\)-unit: changing the integral basis and dividing by \((P c_\pi)^2\) contribute units. The determinant for a symplectic integral basis of \(O\) is \(\Omega_O=\int\omega_O\wedge\bar\omega_O\), up to sign. [DDT, pp. 111–113 and 125–130](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf) · [Česnavičius, proof of Theorem 2.13 and Lemma 5.4, Fourier integrality](https://arxiv.org/abs/1703.02951)
2. **Relaxed order.** DDT Corollaries 3.45(a) and 4.21 now give
   \[
       \#H^1_\Sigma(\mathbb Q,W_\ell)=[m_f]_\ell\prod_{p\in D}[p^2-1]_\ell .
   \]
   Each removed Steinberg Euler factor contributes \(1-p^{-2}\). If \(\ell\in\Sigma\), the additional \(\ell^2\) in Corollary 4.21 combines with \(1-\ell^{-2}\) to give an \(\ell\)-unit. This computation uses the imprimitive level and the integral determinant from step 1. [DDT, Corollaries 3.45 and 4.21](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf)
3. **The ordinary condition at \(\ell\).** Work on a split Tate curve after the adjoint-invariant twist. Set \(A_0=\mathbb Q_\ell/\mathbb Z_\ell\), \(U=A_0(1)\) the upper-right line in \(W_\ell\), and let \(B\) denote the upper triangular trace-zero part. Then \(B/U=A_0\), \(W_\ell/B=A_0(-1)\). DDT §2.4 identifies the ordinary torsion condition with the kernel of restriction to \(H^1(I_\ell,W_\ell/U)\), by taking the direct limit of its finite-level kernel formula. When \(\ell\notin\Sigma\), residual non-flatness makes their minimal condition the same ordinary condition, by their definition before Proposition 2.27. Since \(A_0(-1)^{I_\ell}=0\), one has \((W_\ell/U)^{I_\ell}=A_0\). Its unramified characters are parameterized by the Frobenius value \(t\in A_0\). The obstruction to lifting such a character to \(W_\ell\) is \(\pm2n_\ell t\in H^2(\mathbb Q_\ell,A_0(1))=A_0\): conjugation on \(\operatorname{diag}(1,-1)\) gives the extension class \(\pm2[q_{\rm Tate}]\), and its cup product with the unramified character evaluates by local reciprocity to this valuation. Every \(t\) killed by \(2n_\ell\) lifts by the cohomology exact sequence. The kernel on \(t\) is the image of \(H^1(\mathbb Q_\ell,U)\). This group is covered by \(H^1(\mathbb Q_\ell,\mathbb Q_\ell(1))\) because \(H^2(\mathbb Q_\ell,\mathbb Z_\ell(1))\) is torsion-free. The latter vector space is the sum of the unit line and the line of \(q_{\rm Tate}\). The latter line dies under the same diagonal boundary. The unit line injects into \(H_f^1(\mathbb Q_\ell,V_\ell)\) since the sole rational quotient invariant is diagonal, and spans it by Dummigan Proposition 5.3. Thus the image is exactly \(H^1_f(\mathbb Q_\ell,W_\ell)\); the ordinary/finite index is \([n_\ell]_\ell\), also when this equals 1. [DDT, Lemma 2.25 and §§2.4, 2.7](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf) · [Dummigan, Proposition 5.3](https://doi.org/10.4310/mrl.2003.v10.n6.a3)
4. **Global change of local conditions.** At a bad \(p\notin D\cup\{\ell\}\) a full tame transvection makes \(W_\ell^{I_p}\) the single divisible upper-right line, so the torsion unramified and finite conditions coincide. They also coincide at all good \(p\ne\ell\). At \(p\in D\) the DDT condition is unrestricted. Its quotient by the finite condition is dual to \(H^1_f(\mathbb Q_p,T_\ell^*(1))\) and has order \([p^2-1]_\ell C_{p,\ell}\), by (2) and the local critical Euler factor. The local finite lattice has rank zero here, so its cardinality is the order of \(H^0(\mathbb Q_p,W_\ell(1))\). Localization from the relaxed Selmer group onto the direct sum of all these quotients, including step 3, is surjective. Indeed the obstruction in Poitou–Tate lies in the dual of \(H^1_f(\mathbb Q,T_\ell^*(1))\), which vanishes. Newton–Thorne gives \(H^1_f(\mathbb Q,V_\ell)=0\). The global dimension formula for this adjoint and its Tate dual gives equal finite-condition dimensions at each coefficient prime, so the dual vector Selmer also vanishes. Finally \(H^0(\mathbb Q,W_\ell(1))=0\) by irreducibility as above, which kills the torsion kernel in the integral dual group. This is the change-of-condition exact sequence underlying DFG Lemma 2.1, applied also to the finite quotient at \(\ell\). Dividing the order in step 2 by the local indices proves
   \[
          S_\ell=\frac{[m_f]_\ell}{[n_\ell]_\ell\prod_{p\in D} C_{p,\ell}}
                 =\frac{[m_f]_\ell}{B_\ell}.
   \]
   In the final equality the normalized diagonal comes from (2a) or Dummigan, and \(C_{p,\ell}=1\) at the other finite places. The argument proves (1) at all irreducible odd primes in the stated family. [DFG, §§2.1–2.2, especially pp. 695–696 and p. 700](https://www.numdam.org/item/ASENS_2004_4_37_5_663_0.pdf) · [Newton–Thorne, Theorem B](https://arxiv.org/abs/1912.11265)

For \(\ell\ge5\), \(h_\ell=1\). Absolute irreducibility excludes a residual trace-zero invariant. A twisted invariant would give a nonzero intertwiner between irreducible two-dimensional representations differing by cyclotomic twist, whereas their determinants differ by the nontrivial square of the cyclotomic character. At 3 one can at least bound both global invariants uniformly. A primitive trace-zero invariant matrix modulo \(3^k\) commutes with complex conjugation. In its integral \(+,-\) basis the matrix is \(\operatorname{diag}(x,-x)\) with \(x\) a unit. Its two eigenlines are Galois stable. A rational cyclic isogeny of 3-power degree has degree at most 27, so \(k\le3\). For a primitive twisted invariant \(X\), determinants give \((\chi^2-1)\det X=0\bmod 3^k\). Choose \(\chi\equiv2\bmod9\). The image of \(X\bmod3^{k-1}\) is a Galois-stable cyclic direct summand if \(k\ge2\), by Smith form. Thus \(k\le4\). The two rank-three torsion modules give the sufficient bound \(h_3\le3^{21}\). On irreducible 3-torsion DDT Lemma 3.24 gives \(h_3=1\), including when \(3\mid n_2\). The uniform bound applies also at a reducible prime. It does not compute the Selmer length there. [Rational isogeny classification](https://doi.org/10.1016/0022-314X(82)90025-7)

**Arithmetic witnesses.** At \(N=2534\) the optimal orders at \(2,7,181\) are \(44,1,2\). At the good primes 3 and 5 all local factors are units. Thus \(S_3=9,\ S_5=125\), accounting for the entire odd new denominator. For the good prime 11, (2) gives \(C_{2,11}=11,\ S_{11}=1\). At level 1230 the optimal orders at \(2,3,5,41\) are \(16,2,4,1\), with irreducible \(O[3]\). The minimal case gives \(S_3=3\) at a bad coefficient prime.

At the record conductor the optimal orders at \(2,3,5,7,11,23\) are \(68,2,6,3,2,4\). The rational isogeny class has no 3-isogeny. At 3 take \(\Sigma=\{5,7\}\), \(NP=1859550\), \(P=35\). Its degree has 3-part 81. Each omitted Euler factor contributes a factor 3, so the relaxed order is \(81\cdot3\cdot3=729\). At both 5 and 7 the critical local factor is 3, making the two changes of local condition have order 9 each. The ordinary condition at 3 is already finite since \(3\nmid n_3=2\). Therefore **\(S_3=729/(9\cdot9)=9\)**. At coefficient primes 5 and 7 the minimal theorem gives \(S_5=5,\ S_7=7\). At 17 one gets \(C_{2,17}=17,\ S_{17}=1\). The matched control has \(S_{13}=13\). All three odd factors of the record's new denominator are thereby accounted for by strict torsion adjoint Selmer orders. This identification at 3 uses the new four-step comparison, beyond the hypotheses of the minimal Theorem 3.53.

The same local computation isolates what remains open for reducible 3. For each of the record and the reducible 2730 control, \(3\nmid n_2\). In a local Tate basis at 2, inertia therefore contains a full upper unipotent modulo every \(3^j\). Its centralizer in the trace-zero matrices has just the upper-right coordinate. Frobenius at 2 multiplies that coordinate by 2 before a cyclotomic twist and by 4 after one. Consequently the untwisted global invariant is zero and the twisted global invariant has at most three elements. On the record, irreducibility of \(O[3]\) follows from the absence of a cyclic 3-isogeny in the computed class. A nonzero invariant upper-right matrix would give a stable kernel line, so \(h_3=1\). On the reducible control the global line \(L\subset O[3]\) supplies \(\operatorname{Hom}(O[3]/L,L)(1)\) of order 3. Its character is trivial since both diagonal characters take values in \(\mathbb F_3^\times\) and their product is cyclotomic. Thus \(h_3=3\) there.

On the reducible control at 2730 the effective factor at 3 is 3 and the one at 7 is 9, giving \(B_3=27\). Its degree has 3-part 27. Here (1) **predicts conditionally** \(S_3=3\), using \(h_3=3\). Its Fourier new 3-part is 9. Thus the two curves have the same new 3-part with distinct comparisons: the record has proved order 9, while on the reducible control order 3 is the precise remaining test.

The table gives every odd prime dividing the modular degree in the census. Each proven entry lists the torsion Selmer order, the effective local product and the old part at that prime. An exceptional entry records the two known Fourier integers. Rows absent from the table have modular degree a power of two.

| ID | Proven ℓ → (Selmer, local, old) | Exceptional ℓ → (degree part, new part) |
| --- | --- | --- |
| 3 | 3 → (9, 1, 1) · 5 → (125, 1, 1) · 11 → (1, 11, 11) | — |
| 5 | — | 3 → (3, 1) |
| 9 | 5 → (5, 1, 1) · 7 → (7, 1, 1) · 11 → (1, 11, 11) | — |
| 10 | 3 → (3, 9, 9) | — |
| 11 | 3 → (3, 9, 3) · 5 → (1, 5, 5) · 7 → (1, 7, 7) | — |
| 12 | 3 → (3, 1, 1) | — |
| 13 | 3 → (3, 3, 3) · 5 → (5, 1, 1) | — |
| 14 | 3 → (3, 3, 3) · 5 → (5, 1, 1) | — |
| 15 | 3 → (1, 3, 3) · 5 → (5, 1, 1) · 7 → (1, 7, 7) | — |
| 17 | — | 3 → (27, 9) |
| 18 | 3 → (3, 27, 27) · 7 → (1, 7, 7) | — |
| 19 | 3 → (1, 3, 3) · 5 → (5, 1, 1) · 11 → (1, 11, 11) | — |
| 20 | — | 3 → (27, 1) |
| 21 | 3 → (9, 9, 9) · 5 → (5, 1, 1) · 7 → (7, 1, 1) · 17 → (1, 17, 17) | — |
| 22 | 3 → (1, 9, 9) · 13 → (13, 1, 1) | — |
| 23 | 7 → (7, 1, 1) | 3 → (81, 1) |
| 24 | 3 → (1, 3, 3) · 5 → (5, 1, 1) · 7 → (1, 7, 7) · 11 → (1, 11, 11) · 13 → (13, 1, 1) | — |
| 25 | — | 3 → (81, 9) |

**Why bare \(R=\mathbb T\) is insufficient.** DFG's Thm. 0.2 identifies a specified relaxed Selmer length with \(v_\ell(\eta_f^\Sigma)\). Their Thm. 0.1 identifies the Tamagawa-number determinant line. The relaxed local conditions, the integral periods and the new quotient must all be compared before equating either result to \(v_\ell(r_n)\). Moreover, for a fixed-determinant deformation problem the cotangent module is identified with the corresponding deformation Selmer dual under representability and the prescribed local conditions. Its length and the congruence-ideal length can differ at a non-complete-intersection Hecke algebra, even when \(R=\mathbb T\). Böckle–Khare–Manning give an explicit Wiles defect in Steinberg settings. The recent effective Hilbert-modular bound of Khare–Patrikis also retains residual hypotheses, local errors and original-level congruence data. These results distinguish the mechanism from an unrestricted all-prime Fitting-ideal assertion. [DFG, Thms. 0.1–0.2 and eq. (58)](https://www.numdam.org/item/ASENS_2004_4_37_5_663_0.pdf) · [Böckle–Khare–Manning, Thms. 1.1–1.2](https://arxiv.org/abs/1910.08507) · [Khare–Patrikis, Thm. 1.1](https://arxiv.org/abs/2611.33361)

### A one-sided Selmer bound at both exceptional primes

There is a pointwise result at reducible 3 even without the integral Tamagawa conjecture. There is also a dyadic version on the original Frey lattice. In this subsection \(S_\ell(E)\) always uses \((\operatorname{ad}^0 T_\ell E)\otimes\mathbb Q_\ell/\mathbb Z_\ell\), with local conditions induced from the vector space, including at infinity. These orders are finite by the vector-space vanishing above. Write \(w=\omega(N)\) and \(n_p(E)=v_p(\Delta_E)\) on the minimal model. Define
\[
 L_3(E)=\max\bigl(\{1\}\cup\{[n_p(E)]_3:p\mid N,\ p\ne3\}\bigr),\qquad
 L_2(F)=\max\bigl(\{2\}\cup\{[n_p(F)]_2:p\mid N,\ p\ne2\}\bigr).
\]
The maximum of prime powers is their least common multiple. The following deliberately coarse constants are explicit:
\[
\begin{aligned}
 [r_n]_3 &\le (9L_3(E))^{(2w+1)(2w+3)}S_3(E)
       &&\text{if }E[3]\text{ is reducible, for }E=F\text{ or }O,\\
 [r_n]_2 &\le 2^w(2^{26}L_2(F))^{\,2^{w+1}-1}S_2(F)
       &&\text{for every Frey curve in the even family.}
\end{aligned}                                                        \tag{R}
\]
For fixed \(w\) each displayed loss is a power of \(1+\log c\) times a constant depending only on \(w\). The proof controls first-order Hecke traces with the actual signs and local Galois representations. It gives a one-sided inequality for a torsion group, independently of the integral Bloch–Kato equality at reducible 3. Newton–Thorne's Proposition 2.7 gives a general comparison of pseudodeformations and deformations up to an image-dependent power of the coefficient prime. We give the integral denominators and local finite conditions here. [Newton–Thorne, Proposition 2.7 and Theorem B](https://arxiv.org/abs/1912.11265)

**The order and its generators.** Let \(T\) be the complete local factor of the integral new Hecke image on the Frey sign space at the residual character of \(f\). Let \(\lambda:T\to\mathbb Z_\ell\) be its rational eigencharacter, \(I=\ker\lambda\), and \(\Phi=I/I^2\). The generic algebra is a product of fields, so \(\Phi\) is finite. The length inequality for an augmented order gives
\[
 [r_{n,s}]_\ell=\#\mathbb Z_\ell/\lambda(\mathrm{Ann}_T I)
       \ \le\ \#\Phi=\#\operatorname{Der}_{\lambda}(T,\mathbb Q_\ell/\mathbb Z_\ell).
\]
The first equality follows since an annihilator is supported on the \(f\)-factor and its value there is the coefficient of \(e_f\). The derivations are over \(\mathbb Z_\ell\) and factor through the finite cotangent module. At reducible 3 good reduction is impossible by the supersingular calculation above. Thus \(\ell\mid N\) in both applications, and every bad \(U_p\) is a scalar on this sign space. The traces \(t(g)\) of the characteristic-zero newform representations, viewed together over the local field factors, generate \(T\). Indeed these traces at good Frobenius elements include all its remaining Hecke generators. Chebotarev and closedness of a finite \(\mathbb Z_\ell\)-lattice give \(t(g)\in T\) for all \(g\). [DDT, (5.2.3) and Theorem 3.1](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf)

At 3 the two residual characters are \(1,\bar\chi\), where \(\chi\) is cyclotomic. They take values in \(\mathbb F_3^\times\), are unramified away from 3 by semistability, and have product \(\bar\chi\). The only nontrivial quadratic field unramified at every finite prime outside 3 is \(K=\mathbb Q(\sqrt{-3})\). Over \(K\), every field factor has unipotent residual image, because all its residual traces and determinants agree with those of \(f\). The product image over \(K\) is pro-3 and unramified outside the primes over \(N\). It needs at most \(d=2w+1\) topological generators. Indeed the maximal such pro-3 group has generator rank \(\dim H^1(G_{K,S},\mathbb F_3)\le\#S+1\) by Kummer theory: \(K\) contains \(\mu_3\), has class number one and has a single unit generator modulo cubes. The pro-3 Frattini quotient gives the claimed rank. Adjoin complex conjugation to generate the full product image. In stable bases diagonalizing conjugation, write a generator as \(\bigl(\begin{smallmatrix}a_i&b_i\\c_i&d_i\end{smallmatrix}\bigr)\) across the field factors. The two diagonal entries belong to \(T\) by the half-sum and half-difference of the traces with and without conjugation. Also \(b_i c_j=a(g_i g_j)-a_i a_j\in T\). The diagonal entries of any word are polynomials in the \(2d+d^2\) elements \(a_i,d_i,b_i c_j\). Every off-diagonal entry in a closed matrix-index path pairs with one of the opposite type. Inverses use the scalar cyclotomic determinants. The algebra generated this way is finite over \(\mathbb Z_3\), hence closed. This bounds the number of generators of \(\Phi\) by \(d(d+2)\).

At 2, each residual product factor has trace zero and determinant one on the full Galois group. Each matrix is unipotent modulo its residue field, so the finite residual image is a 2-group and the integral product image is pro-2. Kummer theory over \(\mathbb Q\) bounds its generator rank by \(w+1\), counting \(-1\) and the primes dividing \(N\). For \(m\) matrix generators, the traces of the \(2^m-1\) nonempty ordered words without repeated letters generate the entire trace algebra, integrally even at 2. To see this, use Cayley–Hamilton for inverses and squares, and reorder adjacent letters with
\[
 AB+BA=\operatorname{tr}(A)B+\operatorname{tr}(B)A+
   (\operatorname{tr}(AB)-\operatorname{tr}(A)\operatorname{tr}(B))\,1 .
\]
The correction words are shorter, and a swap reduces the number of inversions. This proves the dyadic generator bound for \(\Phi\).

**Lifting a derivative of the traces.** In the rational product of the field representations choose bases making complex conjugation diagonal with entries \(+1,-1\), in either order. On the reference lattice use an integral such basis. At 2 this is possible because \(F[2]\) is rational, so both \((1\pm\rho_F(\mathrm{conj}))/2\) preserve \(T_2F\). Write the four entries of the universal product matrix as \(a(g),b(g),c(g),d(g)\) in this paragraph. The entry \(c(g)\) denotes a matrix coordinate. At 2 the trace formulas give \(2a,2d\in T\) and \(4b(g)c(h)\in T\). At 3 the corresponding entries and products are already integral in \(T\).

Choose \(u,v\) minimizing the valuations of the reference entries \(\beta=b_f(u)\), \(\gamma=c_f(v)\), respectively. If every reference lower entry is divisible by \(\ell^j\), the first basis line modulo \(\ell^j\) defines a rational cyclic \(\ell^j\)-isogeny. The upper entries give the second line. On \(F\) a cyclic 2-power isogeny has degree at most 8 by the extra rational 2-line and the rational isogeny classification. Hence both valuations are at most 3 at coefficient prime 2. At 3, \(O\) has the same 3-adic lattice, up to isomorphism, as a curve with full rational 2-torsion: first take the odd part of \(F\to O\), then the prime-to-3 part. A full-2-torsion curve with a 9-isogeny would give a rational cyclic 36-isogeny by adjoining distinct 2-lines at the two ends. Two distinct rational 3-lines would give a 9-isogeny starting from the quotient by one of them, which still has full 2-torsion. Both are excluded. Consequently the reducible reference has exactly one stable line modulo 3 and none modulo 9. Conjugation has distinct eigenvalues modulo 3. Exchanging its two coordinates if necessary gives \(v_3(\beta)=1,\ v_3(\gamma)=0\). [Part 1, §4, rational cyclic isogeny argument](astra_w19_z5_high_quality_abc_congruence_anatomy.md#4-components-optimal-isogenies-and-the-odd-prime-classification)

Put \(H=b(u)c(v)\), \(B_g=b(g)c(v)\), \(C_g=b(u)c(g)\). Take \(s=1\) at 3 and \(s=16\) at 2. The scalar \(K=s\gamma H\) and every entry of the following matrix belong to \(T\):
\[
 M_g=
 \begin{pmatrix}K a(g)&sH B_g\\s\gamma^2 C_g&K d(g)\end{pmatrix},
 \qquad k=\lambda(K)=s\beta\gamma^2,\qquad \lambda(M_g)=k\rho(g).
\]
The reference representation here is \(\rho\) on \(T_\ell E\). In a field factor with \(H\ne0\), \(M_g/K\) is a diagonal conjugate of the representation. When \(H=0\), \(M_g\) is strictly lower triangular. In both cases
\[
 M_gM_h=KM_{gh},\qquad \det M_g=K^2\chi(g),\qquad
 \operatorname{tr}M_g=Kt(g).
\]
For a derivation \(D\) set \(X_g=k(DM_g-\rho(g)DK)\) and \(z_g=X_g\rho(g)^{-1}\). Differentiate the three identities at \(\lambda\). They give respectively the 1-cocycle rule for \(z\), \(\operatorname{tr}z_g=0\), and \(\operatorname{tr}X_g=k^2Dt(g)\). The multiplications by \(k\) hold in the torsion module, without dividing by a nonunit. The cocycle is continuous. A coboundary changes \(X_g\) by a commutator with \(\rho(g)\) and has trace zero. Thus the loss in recovering the derivative from the cohomology class is killed by \(k^2\), where \(v_3(k)=1\) and \(v_2(k)\le13\).

**Imposing the finite local conditions.** At every \(p\mid N\) all forms in the fixed sign space have the same unramified Steinberg character \(\epsilon_p\). After removing it, the local representation in each field factor is an extension of 1 by \(\chi\). For \(p\ne\ell\) this is the conductor-one local representation, and at \(p=\ell\) it follows directly from toric uniformization. Indeed the \(p\)-new quotient has toric reduction: the abelian part of the two-component modular special fibre comes from the lower level and is old. The torus and the rational period lattice have the sign \(\epsilon_p\) on this field factor, as seen on a prime-to-\(p\) Tate module. The uniformizing exact sequence gives the submodule of torus torsion and quotient of periods modulo \(p^j\) also on \(p^j\)-torsion in characteristic zero. This supplies the same two characters at \(p=\ell=2\). [DDT, Theorem 3.1(e),(g) and its proof, pp. 86–87](https://www.math.mcgill.ca/darmon/pub/Articles/Expository/05.DDT/paper.pdf) · [Grothendieck, SGA 7 I, Exposé IX](https://doi.org/10.1007/BFb0068694)

On \(G_p\), remove \(\epsilon_p(g)\) from \(M_g,\rho(g),X_g\) and denote the results by primes. The identity \((M'_g-K\chi(g)1)(M'_h-K1)=0\) holds because the second factor lands in the line killed by the first on every nonsingular field factor. Products of the singular matrices vanish as well. Differentiating gives
\[
 X'_g(\rho'(h)-1)+(\rho'(g)-\chi(g)1)X'_h=0,\qquad \operatorname{tr}X'_g=0.
\]
The trace equality uses the fixed sign, which makes \(t'(g)=1+\chi(g)\) constant on all factors. In the reference Tate basis write \(\rho'(g)=\bigl(\begin{smallmatrix}\chi_g&q_g\\0&1\end{smallmatrix}\bigr)\), \(X'_g=\bigl(\begin{smallmatrix}A_g&B'_g\\C'_g&-A_g\end{smallmatrix}\bigr)\).

* At \(p\ne\ell\), choose a tame inertia element \(\tau\) with \(\chi_\tau=1\), \(q_\tau=t\) of valuation \(v_\ell(n_p(E))\). The second column with \(h=\tau\) gives \(tA_g=q_gA_\tau\) and \(tC'_g=(1-\chi_g)A_\tau\). Subtract the coboundary \(Y\rho'(g)-\rho'(g)Y\) from \(t X'_g\), with sole entry \(Y_{21}=-A_\tau\). Only the upper-right entry survives.
* At \(p=\ell\), choose \(\sigma\) with \(\chi_\sigma=-1\), possible in the local cyclotomic extension. The first column with \(h=\sigma\) gives \((\chi_\sigma-1)A_g=-q_g C'_\sigma\) and \((\chi_\sigma-1)C'_g=(\chi_g-1)C'_\sigma\). Use \(Y_{21}=C'_\sigma\). Multiplication by \(\chi_\sigma-1\) and subtraction of the coboundary again leaves only the upper-right entry. Its cost is one factor of 2 at 2 and a unit at 3.

The resulting local class comes from \(H^1(\mathbb Q_p,(\mathbb Q_\ell/\mathbb Z_\ell)(1))\). It lifts from \(H^1(\mathbb Q_p,\mathbb Q_\ell(1))\) since \(H^2(\mathbb Q_p,\mathbb Z_\ell(1))=\mathbb Z_\ell\) is torsion free. In the rational adjoint the Tate-parameter line dies by the boundary of \(\operatorname{diag}(1,-1)\), which gives \(\pm2[q_{\rm Tate}]\). This is the whole rational Kummer space at \(p\ne\ell\). At \(p=\ell\) the remaining unit line is crystalline and maps into the finite local condition by functoriality. Good primes give unramified classes already in the finite condition, since the unramified divisible module is its inertia invariants. At the real place multiplication by 2 kills \(H^1\) when \(\ell=2\). Thus \(D\mapsto L_\ell(E)[z]\) takes values in the strict global torsion Selmer group.

A derivative in the kernel is killed by \(L_\ell(E) k^2\) on every trace, hence on \(T\). An abelian \(\ell\)-group with at most \(e\) generators has at most \([L_\ell(E)k^2]_\ell^{\,e}\) elements killed by this scalar. Combining the cotangent inequality, the generator counts, and the sign bound proves (R). Finally \(n_p(E)\ll\log(2c)\) by the minimal discriminant of \(F\) and the degree-eight isogeny bound. This proves the claimed fixed-\(w\) loss. The verifier tests trace recovery and cocycles for derivations of split orders with torsion coefficients, singular field factors, the two local matrix identities, and the isogeny bounds on every census row.

## 5. The abc equivalence that follows, and the ERH gap

Define \(D_2=2^{v_2(r_n)}\), \(E_{\rm exc}=\prod_{\ell\ {\rm odd},\,\ell\notin G}[r_n]_\ell\), \(S_G=\prod_{\ell\in G}S_\ell\), \(B_G=\prod_{\ell\in G}B_\ell\), and \(u_G=\prod_{\ell\in G}[u_F]_\ell\). The only possible exception is 3 when \(O[3]\) is reducible. Thus \(E_{\rm exc}=[r_n]_3\) in that case, and \(E_{\rm exc}=1\) otherwise. Equation (1) on its proved range gives the exact, unconditional identity
\[
                       \boxed{D_2 E_{\rm exc} S_G=r_n\,u_G/B_G.}          \tag{3}
\]
By (2) and the diagonal formulas,
\(1\le B_G\mid\prod_{p\mid N}n_p^2\).
Part 1 bounds this product by \(c^{o(1)}\): the isogeny changes each Frey order by a rational factor whose numerator and denominator divide its degree, and the Frey product is bounded by a divisor function of \((abc)^2\). Also \(1\le u_G\le u_F=c^{o(1)}\). Both estimates are uniform, including varying \(\omega\).

For \(Y=1+\log(c/a)\) the two-sided period estimate is \(A(O)\asymp Y/c\). The primitive symmetric-square value satisfies \(L(1)=N^{o(1)}\) and \(L(1)^{-1}=N^{o(1)}\) unconditionally. Thus \(\log r_n=\log N+\log c+o(\log c)\) uniformly as \(c\to\infty\). Here \(\log Y=O(\log\log c)\) and \(N\le abc\le c^3\). Equations (1)–(3) give
\[
 \begin{split}
 c\ll_\epsilon N^{1+\epsilon}\quad(\forall\epsilon>0)
 &\ \Longleftrightarrow\quad r_n\ll_\epsilon N^{2+\epsilon}\quad(\forall\epsilon>0)\\
 &\ \Longleftrightarrow\quad D_2 E_{\rm exc}S_G\ll_\epsilon N^{2+\epsilon}
                                      \quad(\forall\epsilon>0).
 \end{split}                                                             \tag{4}
\]
The reverse implication absorbs \(o(\log c)\) on the left before comparing \(\log c\) with \(\log N\). The same equivalence holds on any subfamily with the corresponding uniform quantifiers. Along an unbounded family \(c\ge N^{1+\delta}\), \(\delta>0\) fixed, both \(r_n\) and \(D_2E_{\rm exc}S_G\) are at least \(N^{2+\delta-o(1)}\), uniformly in \(\omega(N)\). [Part 1, §5, uniform old and analytic estimates](astra_w19_z5_high_quality_abc_congruence_anatomy.md#5-where-a-fixed-power-abc-failure-must-appear) · [Watkins, Lemma 3.4](https://arxiv.org/abs/math/0408126)

**Pointwise conclusion at fixed \(w\).** Equation (R) absorbs \(E_{\rm exc}\) into \(S_3\) with logarithmic loss at most \(O_w(\log(2+\log c))\). Equation (3) therefore gives the following two unconditional necessary conditions on the original sequence:
\[
\boxed{\displaystyle
 D_2\prod_{\ell\ {\rm odd}} S_\ell(F)\ \ge\ N^{2+\delta-o_w(1)},\qquad
 \prod_{\ell\ {\rm prime}} S_\ell(F)\ \ge\ N^{2+\delta-o_w(1)}.}       \tag{4a}
\]
The first inequality also holds with \(O\) for \(F\). At an irreducible odd prime the two lattices are isomorphic since the Frey-to-optimal degree is prime to that prime. At reducible 3 use (R) on the selected lattice. For the second inequality use the dyadic half of (R) on \(F\). In each case the lower estimate before comparing conductors is \(\log N+(1-o_w(1))\log c\). This proves the stated exponent even when \(\log c/\log N\) is large. If \(r_n^{\rm odd}=N^{o(1)}\), the same calculation gives \(S_2(F)\ge N^{2+\delta-o_w(1)}\) on its own. If \(D_2=N^{o(1)}\), the full odd product alone satisfies that lower bound. Equation (4a) does not give a two-sided length comparison at a reducible prime.

If the family in (4) is *all* primitive positive triples with \(32\mid abc\), its all-\(\epsilon\) assertion is also equivalent to qualitative rational abc. Indeed, for an arbitrary triple switch \(a,b\) if necessary so that \(a\) or \(c\) is even. The primitive triple \((a^5,c^5-a^5,c^5)\) has product divisible by 32 and radical at most \(5R c^4\), using \(c^5-a^5=b(c^4+c^3a+c^2a^2+ca^3+a^4)\). Applying the restricted bound with \(\eta=\epsilon/(5+4\epsilon)\) gives \(c^{1-4\eta}\ll_\eta R^{1+\eta}\). This proves the converse qualitative implication. The construction can introduce primes and does not preserve fixed \(\omega\) or the archive's prescribed explicit constant. [Archive rational quantifiers](../../statements_only/statements_only/AbcInequalityRationals.lean#L40-L49)

**An unconditional test using the full odd Selmer product.** The fifth-power construction actually avoids reducible 3-torsion outside a *finite* set of primitive inputs. Over the Legendre line \(\lambda\) consider the degree-four cover parametrizing a line in \(E_\lambda[3]\). Its geometric monodromy on \(\mathbb P^1(\mathbb F_3)\) is \(\mathrm{PSL}_2(\mathbb F_3)\) of order 12. Indeed the two Legendre cusp monodromies are represented projectively by the upper and lower transvections with entries \(2,-2\), which generate \(\mathrm{SL}_2(\mathbb F_3)\) modulo scalars. The third cusp is their inverse product. Each has cycle type \((3)(1)\), and the level-three line cover is étale elsewhere. After pullback by \(\lambda=s^5\) the cover remains geometrically connected since its Galois closure has degree 12, prime to 5. The two ramified cusps of the power map still have order-three projective inertia, and the cusp 1 has five preimages. Riemann–Hurwitz for the degree-four projection of the normalization gives \(2g-2=-8+7\cdot2=6\), so \(g=4\). The verifier checks the three inertia permutations and group order. Faltings's theorem gives finiteness of the rational points of this fixed curve. The argument requires no enumeration of those points. [Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*](https://doi.org/10.1007/BF01388432)

For the transformed triple take \(s=a/c\). The Frey is a quadratic twist of the Legendre curve of parameter \(s^5\), up to rational reordering of the three roots. Quadratic twisting acts by scalars on 3-torsion and preserves its lines. Thus a rational 3-isogeny on the transformed curve would give a rational point on that genus-four cover. A rational \(s\in(0,1)\) determines at most one ordered primitive input. Absorbing finitely many exceptions into the implied constant, the preceding fifth-power height estimate proves
\[
 \boxed{\mathrm{abc}_{\mathbb Q}^{\rm qualitative}\ \Longleftrightarrow\
  \forall\epsilon>0,\quad D_2(O)\prod_{\ell\ {\rm odd}}S_\ell(O)
      \ll_\epsilon N^{2+\epsilon}\quad
  \text{on the even Frey family with irreducible }O[3].}                 \tag{5}
\]
Every unbounded violating family with exponent \(\delta\) gives, on this irreducible test family, a violation with exponent at least \(\delta/(5+4\delta)-o(1)\) in \(c'\) versus \(N'\). This follows from \(c'=c^5,\ N'\le5Rc^4\). Its dyadic times full odd Selmer product is at least \((N')^{2+\delta/(5+4\delta)-o(1)}\). The pullback can increase \(\omega\). At the original conductor the sharper exponent \(2+\delta-o(1)\) follows from (4) when 3 is irreducible, or from (4a) at fixed \(\omega\) even when 3 is reducible.

**The original reducible curve.** Assume the integral formula (1) also at its remaining prime 3 with the declared Néron and Bloch–Kato conditions. Put \(B_{\rm odd}=\prod_{\ell\ {\rm odd}}B_\ell\) and \(h_{\rm odd}=\prod_{\ell\ {\rm odd}}h_\ell\). Then the **exact conditional** identity is
\[
              D_2\prod_{\ell\ {\rm odd}} S_\ell
              =r_n\,u_F^{\rm odd}\,h_{\rm odd}/B_{\rm odd}.
\]
Equations (2) and (2a), together with the diagonal calculation for \(\ell\ge5\), give \(1\le B_{\rm odd}\mid\prod_{p\mid N}n_p^2=c^{o(1)}\). In fact \(h_{\rm odd}=h_3\in\{3,9\}\) in the reducible case. The unique residual line in the proof of (R) has distinct submodule and quotient characters \(\alpha,\beta\) with \(\alpha\beta=\bar\chi\). The nonsplit extension has scalar centralizer, so its untwisted trace-zero invariant group vanishes already on 3-torsion. Twisting exchanges the characters and preserves the unique underlying line. A nonzero twisted intertwiner modulo 3 must factor from the quotient into that line, giving exactly one dimension. The entire twisted invariant group is therefore cyclic. For a primitive invariant of order \(3^j\), the determinant argument of §4 gives a stable cyclic direct summand modulo \(3^{j-1}\) if \(j\ge2\). The exclusion of a 9-isogeny in (R) gives \(j\le2\). Hence the asserted all-odd integral comparison alone would imply the qualitative equivalence and the counterexample exponent of (4) for \(D_2\prod_{\ell\ {\rm odd}}S_\ell\). The remaining assumption concerns the global torsion Selmer length at reducible 3 on that original curve. At 2 the exact Fourier factor in the identities is \(D_2\), and (R) gives its one-sided comparison with \(S_2(F)\).

**ERH and the period.** At squarefree level the exact identity reads
\[
                 r_n=\frac{N L(1,\operatorname{Sym}^2 f)}{2\pi u_F A(O)}
                     =\frac{N L(1,\operatorname{Sym}^2 f)}{2\pi u_F}\,e^{H_{12}/6}.
\]
Even granting a symmetric-square GRH estimate \(L(1)\ll_\epsilon N^\epsilon\), the necessary upper bound on \(1/A(O)\asymp c/Y\) is still a height estimate. In fact the required \(N^\epsilon\) estimate for \(L\) already holds unconditionally. An algebraic demonstration of the missing implication takes formal data with \(c\asymp N^{1+\delta},Y=1,L=1,u_F=1\), \(r_n=2^{\lceil(2+\delta)\log_2 N\rceil}\) and \(A=N/(2\pi r_n)\). These obey the numerical bridge, both critical-value bounds and \(A\asymp1/c\), and violate a \(2+\epsilon\) bound for small \(\epsilon\). They are a countermodel to an inference from those estimates, with no assertion that they are realized by elliptic curves. The archive ERH concerns Dedekind zeta functions; even the granted symmetric-square input does not finish this route. Logical independence of ERH and abc is a different, unproved claim. Bounding the odd part alone likewise leaves \(D_2\) in the displayed identity. [Archive ERH](../../statements_only/statements_only/ExtendedRiemannHypothesis.lean) · [Six Gate C benchmarks](../../STRENGTH_LEDGER.md#L13-L23)

## 6. How the certificates work

**The full Fourier order at large squarefree level.** Use the norm-Euclidean Hurwitz order of reduced discriminant 2, with level structures the product of \(\mathbb P^1(\mathbb F_p)\) over odd \(p\mid N\), modulo the projective units. There are \(p+1\) left-unit classes of quaternions of good prime norm \(p\). The vertex permutations give all Atkin–Lehner operators. At the ramified prime the permutation sign is \(a_2\), at the other bad primes it is \(-a_p\). The two degeneracies to each odd lower level give the integral trace kernel. Its sign decomposition and its total rank are checked by oldform multiplicities at every divisor. On each rational sign space the verifier factors a Hecke pencil with squarefree characteristic polynomial. Every irreducible factor cuts out one field of the displayed degree. The actual Frey line is selected by the bad signs and the pencil eigenvalue from point counting. The test repeats the trace comparison through ordinary Sturm on every curve. [Pinned Hurwitz and Manin implementations](../checks/astra_w17_z5_frey_vs_ramanujan_and_sym2_bridge_check.py) · [Prior independent Manin–Fourier calculation](../checks/astra_w19_z5_high_quality_abc_congruence_anatomy_check.py)

For a rational Brandt orbit \(V_g\) choose a vertex \(x\) where its evaluation is nonzero. For \(v\) in a rational basis of \(V_g\), form the series with coefficients \(b(v,T_n x)\). Over \(\mathbb C\) this is a linear combination of the normalized eigenforms by Jacquet–Langlands and self-adjointness. Its kernel on \(V_g\) is Hecke-stable, and evaluation at \(n=1\) is nonzero for some basis vector, so the resulting series span the entire orbit over \(\mathbb Q\). The vertex can vary with the orbit. All good \(n\) through Sturm are obtained by counting quaternion classes of norm \(n\), including imprimitive quaternions for nonsquarefree \(n\). For odd \(n\) one can choose a unique integral associate with its first coordinate of opposite parity to the last three and its first nonzero coordinate positive. Of the 24 unit associates, eight are integral; Lipschitz units permute the distinguished parity position and sign. Each column sum is checked against \(\sigma_1(n)\). Small prime columns are independently rebuilt by the unrestricted 24-unit enumeration. The primitive bad-prime recurrence restores every omitted index.

Let \(C\) have these coefficient columns through Sturm. For an entire orbit \(g\), the coordinate vector of its idempotent is \(C_1\) on its rows and zero elsewhere, where \(C_1\) is the first coefficient column. This follows by evaluating \(a_1(e_g h)\) on every basis form \(h\). The least multiple in \(\operatorname{im}_{\mathbb Z}C\) is the Fourier denominator, by integral Hecke–Fourier duality and the congruence Sturm theorem. Arbitrary rational changes of row coordinates transport the target and the columns together. For an odd prime, operators with a unit \(f\)-value can remove incompatible blocks before the lattice test. For example, a characteristic polynomial at one good prime can eliminate an entire orbit; passing these elimination tests is only necessary. The final Hermite calculation uses *all* Sturm columns. A dual row witnessing the local order on a candidate column lattice is accepted only after it is integral on every remaining column. Stabilization of two successive augmented HNFs proves the chosen prime-power precision is sufficient.

At 2, obtain each sign-space column lattice \(L_s\) in local Hermite coordinates and set \(L=\operatorname{im}_{\mathbb Z_2}C\). The group algebra proof in §3 gives
\[
             2^w\bigoplus_s L_s\ \subseteq\ L\ \subseteq\ \bigoplus_s L_s.
\]
After making an orbit target integral on its own sign space, its remaining denominator is its additive order in the quotient of the direct sum by \(L\). Exact elimination modulo \(2^w\) computes that order for **every** orbit simultaneously. An odd pivot solves its row freely. After exhausting such pivots the residual columns are even. Double any residual target having an odd entry and divide the remaining system by 2, recording the necessary doubling. Induction gives the exact order. For all nine smaller levels the verifier separately computes the Frey dyadic denominator by a localized direct Sturm HNF. This checks both representations of the signed result. The geometric factor uses the monodromy norm and the content on the *saturated* integral trace kernel at 2; restricting to an individual face could miss an index.

**Optimality at the two large levels.** For the twenty rows with \(N<10000\), integral Manin symbols identify the primitive modular period lattice, its cup product and the modular degree. Closed-path interval integrals isolate its \(c_4,c_6\) against the entire rational isogeny class. At \(N=39270,53130\), use a rigorous Petersson integral and the toric degree formula to isolate the optimal candidate without constructing a dense full homology matrix.

In fact, with \(D=4\pi^2\|f\|^2\), one has
\[
 \pi\sum_{h\mid N}\sum_{n\ge1}\frac{a_n^2}{n}e^{-4\pi n/h}
 \ \le D\le\
 \pi\sum_{h\mid N}\sum_{n\ge1}\frac{a_n^2}{n}e^{-2\pi\sqrt3\, n/h}.
\]
The level-one fundamental domain between \(x=-1/2\) and \(1/2\) contains the strip \(y\ge1\) and lies inside \(y\ge\sqrt3/2\). For squarefree \(N\) there is one cusp of each width \(h\mid N\); an Atkin–Lehner operator takes it to infinity. In the \(h\) cosets at this cusp the transformed differential has coefficient \(\pm h^{-1}f((z+j)/h)\), \(j\bmod h\). Integrating the squared norm on a horizontal strip and summing \(j\) kills all cross terms. The remaining \(y\)-integral gives the displayed expression. Through \(n=3h\) the verifier bins \(n/h\) in intervals of width \(1/256\), rounds the positive coefficient weights outward and bounds the exponentials by interval arithmetic. Beyond \(3h\) it sums the explicit geometric tail from \(|a_n|\le 2n\).

Each candidate has an exact rational area ratio \(t\) from its isogeny map and minimal-model differential. An AGM enclosure computes \(A(F)\). The optimal candidate must satisfy \(D=(n_2(O)U/g^2)tA(F)\). For row 21 the norm interval lies in \([12010,14516]\) and selects \(m=1579253760\) uniquely. For row 25 two candidates have identical \(n_2(O)t\). An independent toric calculation at **3** gives \((U_3,g_3)=(442368,1)\). The condition \(n_3(O)U_3/g_3^2=n_2(O)U_2/g_2^2\) singles out \([1,0,1,-945654,-2966648]\) with \(n_3=3\) and \(m=1327104\). The second quaternion model uses the maximal order \(\mathbb Z[\zeta_3]+\mathbb Z[\zeta_3]i\), \(i^2=-1,\ iz=\bar z i\), with the sum of two Eisenstein norms. Its reduced discriminant is 3. Rounding both Eisenstein coordinates gives norm error at most \(2/3\), proving class number one. Its projective units have order six. At every unramified level prime use \(i:z\mapsto s\bar z\) with \(s\bar s=-1\). The 3-involution comes from \(1+2\zeta_3\), and the remaining trace operators isolate the Frey line by an exact one-dimensional joint kernel.

For all 25 rows the AGM with the isogeny ratio, the independently evaluated primitive \(L\)-function, and the modular-discriminant \(q\)-product agree in the height identity. The logarithmic tolerance is \(10^{-46}\) on the smaller levels and \(10^{-19}\) on the two large levels. These decimal checks supplement the exact period expressions. In particular the high-level optimality decisions use the rigorous strip test, supplemented where necessary by the second toric calculation. [PARI modular symbols](https://pari.math.u-bordeaux.fr/dochtml/html/Modular_symbols.html) · [PARI elliptic curves](https://pari.math.u-bordeaux.fr/dochtml/html/Elliptic_curves.html) · [Integral monodromy comparison](../wave-17/astra_w17_axiomd_oldnew_vs_newnew.md)

## Gate C strength ledger

| Canonical anchor | Logical arrow and benchmark | Foundational leverage |
| --- | --- | --- |
| ANCHOR-ABC | **ABC-QUAL-FREY.** Qualitative rational abc \(\Longleftrightarrow\) (4) over the full even Frey family \(\Longleftrightarrow\) (5) on the irreducible test family. A fixed-power failure at fixed \(\omega\) \(\Longrightarrow\) both original-lattice product bounds (4a), including reducible 3. The archive tower intercept remains open. | The period identity and the local conditions on trace deformations pass a lower bound to the full odd torsion product times the dyadic denominator. |
| ANCHOR-AXD | **AXD-DYADIC.** Unconditionally \(r_{n,s}\mid r_n\mid2^{\omega(N)}r_{n,s}\). A purely dyadic fixed-power excess at fixed \(\omega\) forces \(D_{s,2}\ge5\) and \(S_2(F)\ge N^{2+\delta-o(1)}\). The conductor exponent \(2+\epsilon\) remains open. | The projector and the strict dyadic adjoint local conditions identify necessary spectral and Galois behavior. |
| ANCHOR-ERH | **ERH-F12-SIZE.** The primitive critical-value bounds \(\nRightarrow\) the sharp degree bound via this identity alone. No implication about the archive's \(F_{12}\) zero-free benchmark is proved. | The independent period exhibits the missing quantity in a proposed critical-value argument. |
| ANCHOR-ARTIN | **ARTIN-A5-PAIR.** Unconditional use of modular 2-dimensional Galois representations in their proven ranges. No implication to the even icosahedral pair. | The local Tate representation identifies which part of a critical value is a tame adjoint Tamagawa contribution. |
| ANCHOR-DED | **DED-A5-RHO4.** No implication to the nonnormal Dedekind quotient or its \(A_5\) benchmark. | The finite Euler computation specifies the automorphic motive to which these arithmetic identities apply. |
| ANCHOR-GEOM | **GEOM-INTERFACE.** The degree-one \(O^{12}\) identity \(\Longrightarrow\) the exact height column; no higher-dimensional global height bound. | The minimal Néron frame and the modular period lattice give a common normalization for height and modular degree. |

[Canonical benchmark definitions](../../STRENGTH_LEDGER.md#L13-L23)

## Universal Dual-List A — open questions and limits

1. Can the dyadic depth *inside a fixed sign and residual character* be bounded at fixed \(\omega(N)\) on a scale small enough to force a polynomial odd part? The fixed-level dimension bound leaves this open. The examples exclude allocating a prime on the basis of \(q\) or \(v_2(\Delta_F)\).
2. Establish the exact pointwise integral comparison at reducible 3, or control the reverse inequality in (R). The 2730 test has \(B_3=27,\ h_3=3,\ [m]_3=27,\ [r_n]_3=9\). Its predicted \(S_3=3\) remains open here. Equation (4a) already gives original-level necessity at fixed \(\omega\). The genus-four cover gives the global two-way qualitative test.

3. The bounded search establishes neither global quality records nor population frequencies. At fixed \(\omega=3\) it supplies no magnitude-matched near-one control for conductor 2534. The eight exact-level pairs and one near-level pair support the finite statements in §2.
4. The abstract numerical countermodel isolates a gap in one ERH route. The full archive ERH/abc logical relation, the tower constants, and existence of an infinite violating sequence are unresolved here.

## Universal Dual-List B — load-bearing results

1. The sign comparison, the transfer of prime parts between Fourier and Brandt lattices, the residual-degree obstruction and all-orbit fixed-level maxima are unconditional. The integral group-algebra example permits unbounded aggregate depth with pairwise modulus four. The ordinary Fourier Sturm order includes congruences from high-degree partners invisible in a rational-curve comparison. At 2534 one such partner has degree ten.
2. The 53,130 comparison has two growing primary factors and unchanged cross-sign index. The more dyadic-power-heavy row at 39,270 has fewer binary digits and a larger odd factor than the higher-quality odd-power-heavy row. The 2-power output at 2534 has a wholly odd new denominator.
3. The nonminimal DDT eigenlattice is saturated by its unit first coefficient and residual irreducibility. Imprimitive Euler factors cancel the change from relaxed to finite conditions, including the ordinary/finite index \([n_\ell]_\ell\) at multiplicative \(\ell\). This gives the record's \(S_3=9\) and the good-prime orders 9 and 125 at 2534. The connected genus-four test cover gives (5) with the full odd torsion product.

4. On reducible 3-torsion the trace-recovery kernel is killed by 9 before imposing the local conditions. At 2 the full rational 2-torsion makes the complex-conjugation eigenspaces integral on the Frey lattice. Together with the local Steinberg identities and the pro-\(\ell\) generator bounds these give (R) and (4a).
5. The Petersson strip estimate and the discriminant-three monodromy certificate distinguish optimal curves at large levels. They connect finite Brandt spectra to the exact \(O^{12}\) period and height independently of a curve database.

## Reproduction

Run the following command from the repository root. The optional \(\texttt{--checkpoint DIR}\) argument selects a reusable scratch directory. \(\texttt{--details}\) emits the optimal models, rational period multipliers, monodromy data, Selmer calculations in the specified range and partner indices. A fresh run requires PARI/GP 2.17 or later, a C++17 compiler, and the cached SymPy environment.

~~~sh
uv run --offline --with sympy python3 -B attacks/checks/astra_w19_z5_part2_dyadic_vs_odd_rnew_and_adjoint_selmer_check.py --selftest
~~~

The self-test checks the genus-four monodromy, nonminimal relaxed/strict orders, trace derivatives over torsion coefficient rings, both local matrix reductions, rational isogeny bounds, six supplementary named triples, archive and Part 1 custody, the candidate selection against an independent small brute-force box, all 25 arithmetic rows, both large-level optimal identifications, the ordinary Sturm lattices, all 11 fixed-level maxima, the published tables and mutations of the primary, geometric, period, conductor and partner data. The delivered artifacts are the report, verifier and one wiki inbox submission.
