# Wall-1 Seat 3 · 1-LINEAGE [unchecked] PRE-AUDIT DOSSIER

**Scope.** Fresh same-family AI, zero Bedrock spend. Astra + Astra = 1 lineage. **ZERO 2-family credit.** Review pin `a45afa5c18fbda2a6166fb4d54cb6622db4e0285`.
**Limit.** **BUGS-FOUND-NEEDS-LAB-PATCH**. The 164 verifier accepted a sign-flipped anchor in every case. 189:64 garbles the base of the geometric progression. The 152 citation needs a helper-width argument. No counterexample to the conditional endpoint emerged.

Read [INDEX](../persistent/astra63_wall1_common_theory/INDEX.md) and the 45 papers plus 45 corresponding scripts, exactly 129–142, 147–157, 159–171 and 183–189. Excluded 143–146 and 158. Numbers below mean `CP-W1-NNN.md` in that directory. Script references are relative to its `scripts/`. Later arrivals excluded.

## 1. LOAD-BEARING PROVED

### What the evidence establishes

All 45 pinned scripts printed PASS and exited zero under `python3 -B -O` on the existing AWS worker. None relies wholly on `assert`. Two nonzero guards disappear. No receipt-hash-only mutation was found. These are execution results. No theorem is promoted here.

The determinant sign follows directly from 164:19–23,37–45. Set $z_i=a^ib^{D-i}$ and $(Pv)_i=av_i-bv_{i+1}$. Then $Pz=0$ and $Pv^j=tq e_j$. Left multiplication of $V=(z,v^0,\ldots,v^{D-1})$ by the matrix with first row $e_0^t$ followed by $P$ gives determinant $b^D(tq)^D$ and the left multiplier has determinant $(-b)^D$. When $b=0$ use $e_D^t$ and $(-1)^Da^D$. Thus $\det V=(-tq)^D$ in both cases. The integral construction first solves $Pw=q e_j$ locally and globally, then rounds in $tw+\mathcal O z$. A solution of the scaled equation alone can miss this coset when $t$ shares a factor with the coordinates (164:49).

### Pruning map for the next independent referee

The supplied 03:16Z audit and ledger give eight unconditional imports 172–178, 180, and three **qualified** interfaces 179, 181, 182, with zero refutations. The latter still assume the global height input and the prior paper chains. This pass adds no audit family. Read each shared argument once.

| Path | Read or carry | What to omit |
|---|---|---|
| Cubic transport | Keep 131:14–39 for Hermite rank and heights, 136:21–41 for ghosts and right normalization, or discharge those facts in 183, 186. The declared graph also has 136→175 and 131→176,177. | Retire 129–130 flat shifts, 132–135 adjacent repairs, buffered boxes and 137 cubic assembly as a package. No need to repeat the old 136 aperture proof. |
| Common polarization | 138→139→140, then 141:20–51 readout and 142:8–34 horizontal stack. 139,141 use 136. | Keep 142:36–58 vertical only for the old comparison. |
| Price core | 155:8–19 **premise only**, 147 entropy, 148 recovery, 149 operations, 150 motion, 152 lower bound and 153 insertion. The 153 argument with sizes growing to $T$ is rederived at 187:87–113. | 147 is partly repeated in 148 and 187. No use of 155’s cubic obstruction as a new input. |
| 179→181→182 | 179 directly takes 140–142,147–150,152–154,175,178. Keep 154:92–125 and the two cuts. 151 is a declared dependency of 154, whose proof repeats the needed uniform specialization. Add 180 for this schedule. | Skip 151’s varying-rank partition if using the uniform bounds. Skip old conclusions 170–171. |
| Arithmetic common to 181 and 189 | 156→157 and 159→164 feed 169 with 159. Take 160→161, 162→163, 165–168. Direct calls are 159,161–163,165–169. | Do not import the stronger prime-supply threshold of 169:59–63 or the $T\le2H_o$ restriction of 168:15 as new assumptions. Recheck replacements below. |
| Sharpened endpoint | **All 183–189**. 183,185 plus 131,173,176 feed 186. 187 takes 140–142,147–150,152,153,183,184,186. Then 187 + 188 + arithmetic → 189. Carry 115–117,126,127 as outside-scope elliptic imports for 171,182,189. | 184 replaces the two-cut argument of 151,154. 187 needs only the horizontal part of 142. No dependency on 179–182 as conclusions. |

## 2. CONDITIONAL / PARTIAL / NUMERIC

### Exact interface and checks

**What 187 rules out.** At $H\ge e^{10000X}\max(2,\lceil d^{1/u}\rceil)(1+\delta+\log d)$ and $T\ge H^u$, the following data cannot coexist under the premise and schedule below (187:21–57). A target of log house $\le2H/k$ has alternative nonzero probes of log house $\le3TH$ and weighted sum of local log minima $\le-\zeta TH$. Helpers of log house $\le e^{-390X}H$ have probes of log house $\le e^{-150X}TH$. At $\ge e^{900X}$ primes outside the denominator, matched centres agree modulo $\ell^s$ and helper columns simulate target differences modulo $\ell^{\lfloor e^{-10X}T\rfloor}$ everywhere above $\ell$. For each sufficiently large eligible embedding prime a single matrix certificate of weight $\le C_*TP$ must take $S_1$ to identity and each helper to zero through $\rho TP$. Here $B\ge10^5sW\log R$, $k\ge e^{128(\kappa+1)B}$, $n>k$, $n\ge256f$, $X=nB$, $P=p^{s-1}$, $\log r,\log D\le T$, $\log(r/d_c)\le n$, total list size $\le e^{1000X}$. The earlier 155 version has $H\le T\le2H$, log caps $H$ and cubic field threshold.

**Premise.** At 155:8–19,187:8–19 use $K=F(i)$, normalized local degrees, finite max norm, infinite Euclidean norm. The planar functional is finite off zero, scalar invariant, additive on products, monotone under site restrictions, and gives $w\log\sum e^{H_j/w}$ on direct sums (max for $w=0$), $w$ the half-perimeter. For fixed nonzero $X$, fixed finite support containing infinity, places over 2 and nonintegrality, fixed $\gamma>0$ and $\sum n_v c_v<0$, decompositions $X^{\otimes m}=A_v+B_v$ with $\log F_v(A_v)\le mc_v$ and $H(B_v)\le m(H(X)-\gamma)$ cannot exist for arbitrarily large $m$. **Unformalized Tier 2**. No local functional family or unconditional arithmetic consequence is inferred.

**138–142.** Put $P=p^{s-1}$. On a degree-$d$ row the adjoint is $(q-d)\partial_b$. The commutator is $(q-1-d)\delta_{ab}-x_a\partial_b$ with attained lower bound $q-1-2d$ by Cauchy–Schwarz. Thus positivity of $\sum_i(q_i-1-2d_i)a_i^ta_i$ through $\sum d_i<D$ kills positive Koszul homology and gives freeness through $D$ (138:15–52).

Two specializations remove carries then nonlinear distribution terms. Truncate top generators **jointly**, giving $H_i=(q_i+s-1)P-\sum_{j<s}p^j$. A lost row costs $\ge q_iP$ and is restored with $e_i=q_i$ in the stronger positivity test. $D'=\lfloor(DP-b)/P\rfloor$ after shift $b$ can be zero. Descent needs all finitely many survivor minors for sufficiently large $p$ (139:8–45).

For $n\ge256f$, net failure $\le3\cdot33^f e^{-n/50}<1$. Fractional deletions of mass $n/1024$ lose $\le n((16/15)^2/13+1/256)<n/10$ against Gram $\ge n/2$. With $q\ge2s$, $q_0=q-s+2$, $D=1+\lfloor nq_0/1024\rfloor$, extension through $nqP/2048$ costs $\le qP$ per channel, preserving transverse jets (140:20–52).

Read $N(\omega^{-1}Z)_{\rm extreme}$ after undoing the known mask. Good channels cost $\min(c_j,\lfloor aqP\rfloor)$, free ones $c_j$. The radius at $\beta=3a$ is at most $(4a-3a^2)nqP\le\rho TP$ with $q=\lfloor T/(\gamma_0 n)\rfloor$, $\gamma_0=1/(4096C_*)$, $a=\min(1,\rho\gamma_0)/4$. A slot-zero monomial witnesses sharpness of the sum (141:28–51).

For $X=nB$, $\kappa=10^4/\beta$, split row directions at $3\beta n/4$ before summing over labels. Relative horizontal rank $\le2^n(e^{-3\beta\lambda X/4}+e^{-1500X})\le e^{-\beta\lambda X/2}$ since $\log N\le1000X$ and $\beta\lambda B\ge8\log2$. Vertical rank $\le N(m_-+m_+)^n$ uses unsplit sections (142:19–49).

**147–155.** With $u=(B+\epsilon)/G<1$ for total cost and gain, $\epsilon=\log2$ or zero when the cheap term vanishes at infinity, entropy loss is $w(\mathfrak h_+(u)+u\log2)/(1-u)$, at most $4wu(1-\log u)$ for $u\le1/2$. Take the strict error threshold $\alpha>u$ before its limit (147:21–47).

For $X_0\otimes I_{b_p}$, $b_p\le p^C$, subtract wire cost $a\log b_p$. Fix test power $d$ and auxiliary $J$ **before** prime limsup. Pad $V=X_0^{\otimes d}\otimes J$ to $M=A\max_S b_p^d$ using $\lceil M/b_p^d\rceil$, crop integrally. Rounding costs $<\eta$ for $a\log(1+1/A)<\eta$. Since $\Lambda(V\otimes I_M)\le\Lambda(V)+\frac12\log M$, unbounded $\sum_S\log p/\max_S\log p$ in every tail makes loss vanish against gain $\sum_S\log p/[K:\mathbb Q]$. Exact price is $H(X_0)$ (148:26–73).

Common powers and both auxiliaries leave fewer than $2d$ letters at bounded raw price. Pass primes before word repetitions. Fixed wires cancel. $D_jL_i+L_iD_j=\delta_{ij}$ splits moving slices and the midpoint of endpoint differences halves the cross term for **either** sign. Only fixed dimensions move (149:32–57,150:21–60).

In 151:38–62 the two lifts can differ. Partition by bounded vertical rank for the joint limsup. At baseline $g\log b$, cost $\le(1-z)g\log(r_h/b)+t\log r_v$ on each class. For $g=2\ell$, $z=1/2$, $\ell=.01$, $c_0=\ell\beta\lambda/100$ the saving is $(50-.01)c_0 X\ge49c_0X$.

Equal fibres and invertibility give the value at ordinate zero. The copy restriction has weight $(x-y)^2$, detour $\le e/10$. For $m=\lceil e^{100X}\rceil$ the marked gain is $\ge-5eX+.9e\log m\ge85eX$ above $Z=(m-1)H(U)+P_{\rm ref}+S\log m$, with width excess $e=w-S$ (152:21–66).

At $h=TH$, simulation gives gain $\ge e^{490X}h/2$. First insert differences simultaneously at $M$, then choose the minimum target locally. For $l=m-1,m$, $H(X_l)\le lH(U)+L_c$, $L_c=1+4w(20+\zeta/2)\log2/(\zeta/2)$. Replace $5XH$ by $5XT$ in the Euclidean charge when $\log D,\log r\le T$ (153:23,61–79 and 187:99–113).

Fix test position $j$. The diagonal error uses $U^{\otimes(m-1)}$, the off-diagonal uses $X_{m-1}$ with the slot reinserted locally at $M$. Thus $2m$ groups suffice. The old inequality $85eX\le L_c+n(a_T+S\log C_v)+(2W+4e)\log2$ fails for $e\ge R^{-11}$, $B>R^{1000}$ (154:107–125,155:100–104).

**156–171 and the arithmetic reuse in 189.** For $r$ distinct marks put $E=128rN$. A box on the inverse product of ideals cancels all profiles at cost $(1+\sum e_j)C$. For maximal primitive order $V>0$, $j=\max(1,\lfloor V/E\rfloor)$, $e=\lfloor V/j\rfloor\le2E$ and $j(e-1)\ge V-1-2V/E$. Dropping nonmaximal contacts costs $\le2r^2C_1$ by pair determinants. Deficiency $R\le(r-2-1/N)H$ leaves $125r/E$ before losses and $\ge123r/E$ after them (156:16–34,157:52–56,72–97).

For $s=(2r)^{4E}$, $A=4Es^6$, $\sigma=1/(4E)$ the exact layer $2AP$ has dimension $\ge2\sigma AP\mathcal N$ by simplex cells. After $U=G^e$ the base exponent satisfies $i\equiv-AP Z_1\bmod e$. Counting only these exponents gives equation ratio $\le2r e^{-b}/b<1$, $b=H_{s-1}/(4E)\ge\log(2r)$ (harmonic number). The perturbation cost $(2E+s)(4s+1)P\le2\sigma AP$ leaves $G_0^{A(e-1-e/E)P}$ through weight $P$ after derivatives through $4sP$ (160:28–45,161:35–74).

Principal-unit triangularity gives $f=Y_0^{2AP}g(X/Y)$ with slot-$j$ pole at most $(j+1)p^j$. The carry derivation $(\partial_z-z^{p-1}\partial_Y)^p=\partial_Y$ yields the cofactor elimination. With $a_0=2A$, $a_{j+1}=a_j(a_j+1)/2$, $p>\sum a_j$, the returned homogeneous degree is $D=2A+s(a_{s-1}-2A+s-1)$, derivative cost $\le sP$, multiplier cost $\le(D-2A+s)P$ (162:26–60,163:24–59).

Use $B_{\max}=5rE^2A$, $M=100(D+s+B_{\max}+1)^2$, $\mathcal C=4M$, $t=\Theta^{kM}$. The 164 columns have $J(v)\le\log t-H/2$ at the target. Lift helpers by the product of powers of the contact divisors, invertible modulo $\ell^s$, then fix units digits. Overlap is allowed. For $\Delta=\sum b_jm_{c_j}/k$, $D_*\le H\Delta\le D_*+B_{\max}(C+2H/k)$ and $D_*\ge(2+123r/E)AH$. Hence $\Delta\ge(2+1/(2E))A+1$ with the stated $A$ (159:37–58,169:49–56,74–108).

165:28–54 gives a separate divisor for each contact through $P$. In 166:56–85 work **strictly below** $P$. If every auxiliary vanishes at the target, split $duR_\alpha=A_\alpha+t C_\alpha$ at base-slot exponent $kMP$. From $dV-tdW\equiv\sum(A_\alpha+tC_\alpha)f_\alpha$, take $dV-\sum A_\alpha f_{\alpha,j}$ low and $t(dW+\sum C_\alpha f_{\alpha,j})$ high. Both corrections are essential. Otherwise take $t f_{\alpha,j}$. Common target nonzero, low degree $\le k(d_0-1/3)P$, $d_0=M+\Delta$.

At $\rho=1/(10^4\mathcal C)$ set $J_0=\lfloor\rho T\rfloor$, $j_0=\lfloor J_0/2\rfloor$. Binomial truncation keeps $T-J_0$ factors. Two independent cutoffs in $\Xi_0^P-u$ need $2J_0$, leaving $T-3J_0$. Low slack $1/3-1/4=1/12\ge\rho\mathcal C$. Invert the product jet only at the target, descend by linear consistency. Certificate degree $\le(\mathcal C+4)TP$ (167:38–72).

Full helper columns through $J_0$ leave omitted translation order $\ge s(J_0+1-j_0)\ge\rho T/2$. Retain $T-4J_0$ constants at each minimizing place. $d_0-.24-(1-4\rho)(d_0-.01)\le-.2$. For unrestricted $T\ge H_o=(\mathcal C+1)H$, use $r_m\le\mathcal C(5k\mathcal C T)^f$, $r_m/d_c\le\mathcal C(8k\mathcal C/\rho)^f$, obtaining $\log r_m\le T$ and $\log(r_m/d_c)\le n$ (168:53–80,189:110–131).

Keep two prime pools separate. For embedding primes a bounded tail ratio forces $O(\log\log Y)$ primes up to $Y$, too few to support distinct polynomial values (148:42–44). Alternatively $g(X)=F_0(a+bcX)/c\equiv1\bmod b$ excludes bad primes. Hensel lifts and dyadic summation give $O(L+\log^2 L)$ against $(\deg g)L\log L+O(L)$ on $L<i\le2L$ (170:86–92,189:87–93).

For simulation primes fix $\jmath$ **before** choosing $\ell$. At $b_0=H_o e^{-400X}\ge e^{9600X}(1+\log d)$ the central binomial count gives $\ge e^{3b_0/2}$ candidates. Drop $\le d e^{402X}$ divisors of norms of $\jmath,c_j$, retain $\lceil e^{901X}\rceil$ with log in $[b_0,2b_0]$. This replaces the old linear-in-$d$ supply condition (189:85,103–108).

**183–189 sharpening.** At jumps $w$ expose slots $h<w$. Factor on the right, so $N(gN(Z))=N(gZ)$. Cut $I\le aqP$ and noncentral $I'\le aqP/2$. Central translation preserves the other indices. The span per known mask has ratio $\le((1+a+s/q)/(a/2))^s\le(3/a)^s$ for $q\ge4s$. Preserve the first $b$ coordinates and union-bound lines in the remaining kernel over fewer than $p-1$ masks. Only recover on the appropriate span (183:8–20,29–67).

In 185:8–57 the law is $(P,t)(Q,u)=(P(X+u)+Q,t+u)$. Write $v=u+1$ for ordinary width. $W=v+s-1+\sum_\alpha(s-|\alpha|)$ counts the box. $U=4s(v+s)^{2s-2}$ bounds ambient jumps. For weight $w$ take $w-1$ distinct unused supplementary variables. Successive differences give coefficient one, with no factorial. Keep signed last digit including $\pm B$. Length $\le2^{s+1}W$, prefix and inverse cap $(2^s N L_0 B)^w$, necessary divisibility $L_0^w$.

186:50–95 uses Hermite error $A/N+(b_-+b_+)/b\le(1+32U/a)\sigma$, $A=2sD_0q$. The absolute-height variant is argued at 186:72, beyond the common-denominator wording of 131:33–39. Clip coordinates before forming matrices. Modulo $\ell^s$ the quotient supplies each $\ell^w$. Correct shifts modulo $\ell^{b'}$, $b'=\lfloor e^{-10X}T\rfloor$, including missed offsets. At 186:126–154 the common first path gives one kernel of codimension $\le Db e^{-\lambda B}$, later paths individual ranks $\le Db e^{-\kappa B}$.

The transport output has $\log D\le T$, mask log sizes $\le B,C_m B$, joint summed row heights $\le\zeta TH/4$ for the target and $\le e^{-200X}TH$ for helpers (186:39–47). For $\lambda=(128sW)^{-1}$, $\gamma=\beta\lambda/2$, $\theta=1+1/(8s)$, first crossing $C_m\lambda\ge\kappa+1$ gives $C_m\le2(\kappa+1)/\lambda$. Thus $L_+/(32s)\le4(\kappa+1)B$. Distinguish the following geometric half-perimeter $W_\triangle$ from mask weight $W$.

184:53–84 and 187:68–72,123–140 put $S=|AT_0|$, $z=\ell/S$, $L=zA+(1-z)J_0$, $M=zT_0+(1-z)J_0$ at the side intersection (here $J_0$ is a point). At the ends use horizontal rank after decoding. At the apex prepare all columns and labels locally, sending masks and row. Keep tall packet indices stationary. Subtract $Sn\log b$ at both placements. Rank saving is $zS\gamma X=\ell\gamma X$.

With $t^2=\gamma/10^6$, $t^2/6\le e\le t^2/2$ and $W_\triangle-S=e/(1-z)\le2e$, the max term in
$85eX\le L_c+n(a_T+S\log C_v)+3W_\triangle\log2+\max(0,(W_\triangle-S)\log m-\ell\gamma X)$
vanishes since $101/10^6<.01$. The rest contradicts $\gamma B\ge10^{10} C_m(\zeta^{-1}+\log C_v)$ using $L_c\le10^3 C_m/\zeta$, widths $\le5C_m$.

For the arithmetic parameters use $C_*=\mathcal C+4$, $\rho=1/(10^4\mathcal C)$, $\zeta=1/(100(\mathcal C+1))$. 188:8–90 sets $z=2s-2$, $Y=(u+s+1)^{s-1}$, $R_0=\mathcal C^8Y^2$, $B=\mathcal C^{16}Y^2$, $k=2^{32\mathcal C^6B}$, $n=k^4$. For $s\ge64$, $400s^2\le\mathcal C\le2^{2^{2s}}$, one gets $80\le\log(10000X)/(\mathcal C^{22}Y^2)\le100$. Put $A_0=100\cdot6^z\mathcal C^{22}$, $L=\log(e+\log d)$, $\eta=2^{2^{2s}}$, $G=\max(\eta,(L/(2A_0))^{1/z})$, $\Psi(d)=d^{1/G}$.

For $\mathcal E=e^{10000X}\max(2,\lceil d^{1/u}\rceil)(1+\log d)$, $d^{1/(8G)}\le\inf_u\mathcal E\le\mathcal E(\lceil4G\rceil,d)\le T_4(4s)\Psi(d)$. Upper uses $u+s+1\le6G$, $e^{L/2}\ge8L$ on the active branch and $\log_2(A_0\eta^z)\le2^{3s}$ otherwise. Split lower at $8G$ using $80\cdot8^z\ge200\cdot6^z$.

For **any schedule retaining** $B\ge W^2,k\ge e^B,n>k$, $W\ge(u+1)^{s-1}/(s-1)!$ yields lower exponent $1/(((s-1)!)^{1/(s-1)}L^{1/z})$. Thus the logarithm has matching order $\log d/(\log\log d)^{1/z}$, superpolylogarithmic for the degree factor. The change from $25(2s-3)$ to $2s-2$ is conditional in the application. No lower bound on other methods follows.

**Endpoints.** Write $T_i$ for $i$ iterations of $2^x$, $\mathcal U=T_5(512rN\lceil\log_2(2r)\rceil+3)$. Old 170:40–84 takes $R_0=\mathcal C^{100s^3},B=R_0^{1001},k=2^{2B^4},n=k^4$, so $e^{10000X}\le2^{k^6}\le T_4(6s)\le\mathcal U$. For $H\ge\mathcal U[d^3(1+\log d+\delta)+M_0]$ the conclusion is $R>(r-2-1/N)H$ off the marks. 189:42–85,133–148 replaces the bracket by $\Psi(d)(1+\delta+M_0)$ using $T=\lceil H_o^{\lceil4G\rceil}\rceil$, $T_4(4s)\le\mathcal U$.

171:65–106 and 189:148–173 use $x=j/1728$, $k=[\mathbb Q(j):\mathbb Q]\le d$, hypothesis over $\mathbb Q(j,i)$, $T=1+h(j)+C$, $u=T_4(36867)$, $\Omega=2^u$, $F=k^3$ or $\Psi(k)$. $7/8-5/6=1/24$ gives $T\le24\mathcal B+81+C$ above threshold and $\le\Omega F(\mathcal B+7k)+9+C$ below. For $j=0,1728$ use $9+C$.

At $V=64\Omega dF$, $L=\log(2V)$, $\tau<2^{83}\Omega^2d^2F^2L^2$, $q(P)/T\ge2^{-201}\Omega^{-6}d^{-6}F^{-6}L^{-5}$. Use $L_*=7+u+c\lceil\log_2 d\rceil$ with $c=4,2$ respectively. Coefficient $\lceil2^{205}\Omega^6d^7 F^6L_*^5\rceil$ gives $BQ(P)\ge48dT$ by $Q\ge3q$. Old upper $2^{205}\Omega^7d^{30}$, new $2^{206}\Omega^7d^7\Psi(d)^7$ via $L_*^5\le\Omega\Psi(d)$. $\operatorname{ack}(32,1)\ge T_4(65536)-3>206+7u$.

All twists, dimension one only. Packing yields $(Br)^r\operatorname{reg}\ge(16dT)^r$ for independent generating lists, subgroup count $\le B(\lfloor\sqrt{Bt}\rfloor+1)^r$ including zero rank or threshold. No higher dimension, archive rational tower or fixed polylog result.

### Independent AWS replay

Fresh `local-replay`, Python 3.12.3, `python3 -B -O`, explicit exceptions. `replay.sh` records each status and stdout under `logs/`. SHA-256 of `INPUTS.sha256` is `fb0309345f04a3ea466ff58708b1c25ef7393e92189843dafe42e3027d87ce4b`. The analogous ordered paper manifest hashes to `5b757a3bfe13f88972979e0d5825291e0f38e787ea2faf1af6a0f014f1e4d07d`.
`AUDIT.sha256` covers 122 files including all initial attempts and logs, verified with `sha256sum -c`. Its digest is `9f5c78ab93b57d6e1c6ae744f54b2a188de3edbbb828f688de7ef6b2fb7374af`.

| Independent check | Observation and falsifier |
|---|---|
| `witt_cuts_v2.py` | 28 full factorial Gram blocks including truncation. 42 signed images at $p=5,7$ via $3/2$ singles minus $1/2$ distinct $(+,+,-)$ triples. Removing cancellation breaks the cap. 508 fractional deletion directions. Horizontal ranks for thresholds 1,2,3 were 64,58,20 or 21 against 64,58,22. Vertical ranks 29,63,53 and 31,64,58. Decoded individual supports 43,43, union 44 against 44. |
| `lifts_words.py` | 30 primes for $x^4+1$ lifted to $p^4$, 36 actual perturbed matrix crops, 15 floor failures. 233 entropy bounds, exterior operators for 2–6 generators, 3,750 signed endpoint tables. Split widths 4,1,5 at $d_c=2$. Tagged tensor words for $m=2,\ldots,7$ reconstructed all $m^2$ pairs by $2m$ groups. Wrong reinsertion failed. |
| `arithmetic_v2.py` through the Taylor section, `correction_v4.py` for the last section | 24,380 contact windows, overlapping products and digits. 432 signed determinants including both axis cases, negative $q$ and shared factors. All 240 odd-degree sign mutants rejected. Six sharp mixed corners at $T=24J+5$ with $p>2T$, integral Taylor translations. Paired correction over three fields exposed disagreement at $P$ and earlier failure when one representative is dropped. |
| `homogeneous.py` | Valid 160 grid at $m=1$, 16,128 scaled congruence windows (8,568 nonempty), separate large-$s$ loss tests. Length-two principal unit, sharp pole, carry derivation, minors and perturbed divisors. Transformed $x^3-x-1$ yielded 176 eligible simple-root primes, log ratio 70.88. Unbounded ratios in every tail require the paper argument. |
| `compression_v2.py` and `hermite_shift.py` | Actual length-two slice with $p=5,q=8$, 73 selected rows, 264 tests. Three spans of dimension 198 with union span 264. The common projection preserved readout on each. The wrong mask failed. Hasse corrections mod prime powers failed one term short. Nonmultiple Hermite degrees 9,13,31 gave ranks 2,3,4. |
| `jet_repairs.py` | Independent expansion of translated variable words. 32 matrix products including congruent pairs and signed endpoints, 3,400 prefixes and inverses, horizontal Taylor increments. Reducing the central order by one defeated divisibility. |
| `side_schedule_v2.py` | 40 endpoint charge comparisons at 240-digit precision with the intersection solved from both sides. 75 exact width/constant profiles, normalized crossover on both branches, tower exponent comparisons, transfer and subgroup rounding. Losing one coefficient bit fails the $48dT$ margin at equal log scale. |
| `mutants.py` | In memory only, replacing `V=[z]` by `V=[[-x for x in z]]` left **294/294** determinant signs wrong. Original verifier still reported **11,270 checks, 1,666 mutations killed, PASS**. Bytecode confirmed removal of both valuation guards. |

Retained failed harness trials. The first Witt test exceeded the truncated degree. The first arithmetic test lacked its highest digit. The v2 tail had accidental split divisibility and v3 used a wrong normalization. The v4 tail fixes both. The initial compression spans coincided, so a wrong-mask test could not distinguish them. The first geometric run lost precision subtracting long sides. Only the specified passing sections above support the results. No general number-field construction, global height premise or Lean proof was executed.

## 3. HUNCHES & UNEXPLORED BRIDGES

### Five attacks for a blind referee

1. **139:22–45,140:44–52,141:33–51.** Try to break freeness at exact cutoff $b=DP$ or after several lost rows. Check the lift through both degenerations and that transverse increments survive before applying arbitrary free-channel functionals.
2. **148:26–73,149:38–57,150:44–60,187:87–113.** Swap the order of varying primes, common tests and exterior powers as a negative control. Check the auxiliary support, strict local rate, $-\infty$ branch and the new $T$-dependent Euclidean correction.
3. **161:41–74,162:26–60,163:26–59,166:56–85,167:38–72.** Track every energy and pole through root extraction and invariant differentiation. Try to use agreement through $P$ instead of below $P$ after splitting. Demand the mixed $(J_0,J_0)$ coefficient and one shared inverse.
4. **183:38–67,185:35–57,186:72–154.** Test right normalization with nontrivial lower layers, clipping before multiplication, all missed edges and reverse repairs. Bound the algebraic shift height and show a single common kernel survives repeated reorderings independent of the helper.
5. **184:53–84,187:65–70,116–140,188:64–90,189:85–146.** Force $d_i>d_c$ and distinct mask-dependent decoders. Verify the apex generates every column without a label wire, only fixed indices move, and the gain survives $W_\triangle-S$. Then vary width before denominator exclusions and check both $G$ branches and the all-twist field quantifier.

### Lean 4.34.1 candidates, in suggested order

1. 164:45. Finite matrix determinant of the bidiagonal recurrence with one anchor column. Prove both coordinate cases over an integral domain.
2. 185:14–49. Semidirect product, inverse and single squarefree finite difference over a commutative ring. Iterate over disjoint supplementary indices to get exact integer divisibility.
3. 167:44–62. In a polynomial quotient with independent cutoffs $J$, prove $(x-y)^{2J+1}=0$ and the retained-factor bound by expanding the product.
4. 138:22–38. Monomial raising and weighted lowering commutator including top degree, then the finite sum-of-squares bound. Leave the full Witt degeneration for later.
5. 188:41–45,84–88. Ordinary monomial lower count and the integer split $80\cdot8^z\ge200\cdot6^z$ for $z\ge126$. Add real logarithms separately.

## 4. FAILED / REFUTED / NEGATIVE REGISTER

### Corrections before handoff

* **189:64** literally prints `**Parameters.**+1/(8s)$` as the base. Restore $1+1/(8s)$ as in 186:15,187:29,188:55. This is the sole unmatched inline math delimiter line in the 45 papers. All calculations here used that restored base.
* **152:37 vs 155:72,87–92 and 187:79,116–121.** The stated four-site lemma fixes every helper width to $d_c$. By 168:38–42 the helper order $J$ exceeds $j_0$, so padding alone cannot make a wider helper fit. At the global price step only, split each into blocks of at most $d_c$, zero-pad the last, and store the block number at $M$. Local injection and projection undo each other on the support, preserving $U,Y_0$ prices and the distinguished wire. Equivalently 152:47,54–66 never use uniform helper width. Do not multiply the count used in the rank/height proof. 155:62 already handles decoder columns separately.
* **164 verifier** must compare the signed determinant, include $b=0$ via the other anchor and test negating the stored anchor. **157,189** should explicitly reject a zero argument before the valuation loop. With `-O` zero can loop indefinitely. Neither issue occurred on the supplied inputs.
* Presentation only. The YAML opening fence is glued to the prior prose at 129:69,130:74,131:74,132:77,133:100,134:63,135:99,136:95,137:110,138:74,139:67,140:76,141:79,142:74. No tracked changes made.

### Anti-Goodhart inventory for all 45 verifiers

**A** means the construction, guard, identity or earlier check already forces the result. **B** marks weak controls, limited domains or lost sensitivity. Exact scalar margins and genuine counterexamples remain useful in their stated scope. A counted `kill` need not exercise a changed implementation.

| Script and lines | Diagnosis |
|---|---|
| `verify_cp_w1_129.py:91,121–122,128–129,132` | A divisibility follows from the difference with integral $E$. Guard negates itself. Inverse at 91 already requires a unit. |
| `verify_cp_w1_130.py:113–124` | A loss bound is automatic for $N\le10$ against $27\max\lvert\cdot\rvert\ge27$. Injectivity and actual misses are separate tests. |
| `verify_cp_w1_131.py:87–88` | B rounds $A$ to a multiple of $\nu$, weakening the exact loss in the paper. |
| `verify_cp_w1_132.py:85–86,116–123` | A same product after equality and subset size after filtering. |
| `verify_cp_w1_133.py:125–126` | A only $p\mid ip^k$ and $p\nmid1+p^k$. No inseparable section attempted. |
| `verify_cp_w1_134.py:95–96,99–103` | A unreduced endpoint forced to fail under modular digits, large-$s$ base chosen above bound, literal `abs(-2-1)<=2`. Endpoint is a valid witness. |
| `verify_cp_w1_135.py:125–129` | B one-unit offset is already distinguished by the matched congruence. Does not challenge clipping across a chain. |
| `verify_cp_w1_136.py:69–71,105,113` | A anchor coefficient by definition. B repeated fixed linear thinning witness. The block test at 110 is meaningful. |
| `verify_cp_w1_137.py:93–95,104–105` | B identity rows illustrate stacking. A cancellation leaves $\ell^sx$, automatically zero modulo $\ell^s$, nonzero modulo $p^s$ for the chosen units. |
| `verify_cp_w1_138.py:62–74,134–135` | A scalar commutator expansions, selected nonzero off-diagonal, and rank $q$ impossible in $q-1$ rows. The dimension obstruction is real. |
| `verify_cp_w1_139.py:100–102,112–114` | B strict cap inclusion. A $h-1$ loses to the just-verified equality. |
| `verify_cp_w1_140.py:58,87–88,92–93` | B $f\le11$ norm bound and fixed fourth-moment comparisons. A $n=256f$ makes the remainder zero. No bad frame constructed there. |
| `verify_cp_w1_141.py:57–58,97–99,104–107` | A failure selected by guard, support endpoint repeated twice, `cap+a>cap` and its complement, fixed 21 arithmetic. |
| `verify_cp_w1_142.py:92–94` | A zero rank budget rejected after positivity. The dense stack ranks themselves are useful. |
| `verify_cp_w1_147.py:32,36–38,49,55–57` | A subset of all words, $v=1$ equality, floor complements, self-ratio below one, $B=p^k$ compared to itself. |
| `verify_cp_w1_148.py:35–36,44–52,70,74–76` | A quotient/remainder equality, ceiling minimality and guarded floor, minimum vs maximum to the tenth, `p%p` and `p%(p+1)`. No perturbed lift in these controls. |
| `verify_cp_w1_149.py:36–38,45–46,50,56–57` | A exponents recombine, guard forces deficit, positive fallback forces cost, max vs sum, $a+(m-a)=m$. |
| `verify_cp_w1_150.py:52–54,69–71,77–78` | B opposite signs forced by cancellation, positive slope gap chosen for unsplit formula. A endpoint comparisons reduce to elementary $Q\ge2$. |
| `verify_cp_w1_151.py:50–52,70,75–76,82–84` | B pivot selected nonzero, dimension bound automatic, fixed determinant witness and missing interpolation factor. Actual reconstruction at 48 remains useful. |
| `verify_cp_w1_152.py:46–47,58–62,74–75` | A reverse inequality repeated, nonzero square implies unequal labels, cardinality kill follows exact count. |
| `verify_cp_w1_153.py:63–65,76–77,82–85` | A nonzero omitted term selected, wrong count already excluded, unit makes minimum one. B consecutive-integer lcm illustrates local choice only. |
| `verify_cp_w1_154.py:58–60,69–78,84–88` | A nonzero tail selected, identical scalar products regrouped with nonzero inputs, $c_0=400e$ preset. No row permutation in those scalar pairs. |
| `verify_cp_w1_155.py:38–43,48–53,62–65,72–78` | A lower bounds built into max, weaker converse after 48, weaker radius after 62, floor successor and rescaled branch predicates. |
| `verify_cp_w1_156.py:39–51,55–62,67–72` | A excess exceeds threshold by guard, every extra positive, $g=5a$ makes naive quotient nonintegral. B example demonstrates a missing factor. |
| `verify_cp_w1_157.py:25,49–50,68–71,81–89` | B stripped guard, chosen $2E-1$ and diagonal toy. A overlap guard repeats itself and 71 rewrites 67. Tests 120 and 119 where paper needs 123. |
| `verify_cp_w1_159.py:101–106,112–115` | A recomputes guarded old value. Products are defined to satisfy equations, both factors even. |
| `verify_cp_w1_160.py:34–39,59,72–73` | A strict rising-factorial ratio and weaker post-bound. B grid $A=2,3,5$ below $(m+1)^6$ in every case. |
| `verify_cp_w1_161.py:33–40,53–58,62–64` | A spacing encoded by filter, weaker count, positive slack repeated. B linear `base` cancels at 64, but the surviving Teichmüller congruence has content. |
| `verify_cp_w1_162.py:33–37,75–77,83` | A inverse definition, $y^{2p}=y^p y^p$, prescribed pole exponent repeated, $i\le j$ after cancellation. Actual leading coefficient at 75 matters. |
| `verify_cp_w1_163.py:63–79,100–103,109–110` | A seeded positive $Y$ degree makes derivative nonzero after 78. Equivalent budgets and endpoint, identical zero derivative twice. |
| `verify_cp_w1_164.py:35–45,50–53,66–71,75–78,86–87` | B excludes zero axes, **absolute determinant misses sign**. A built-in coset, $t$ multiple of $g$, $1/n<1$ with reverse kill. |
| `verify_cp_w1_165.py:39–42,93–96` | A minimum implies failed larger power, truncation forces discarded terms, $e$-independent ceiling bound repeated, $k+2e+2>k$. |
| `verify_cp_w1_166.py:67–73,79–81,97–100,115` | A split by construction, built-in divisors, `if !=` then `kill(==)` twice, subtracting positive $k/3$. The witness count at 103 still has content. |
| `verify_cp_w1_167.py:30–31,96–100,104–108` | B $T=3J+2$ outside $12\mathcal C J\le T$. A nonzero guard after equality, floor and weaker positivity, `2*J < J+J`. |
| `verify_cp_w1_168.py:46–49,58–59,65–69,97–98,105,109–110` | B toy $T=6J+1$, powers of 2 and 3. A two failure-selected kills, weaker binomial cap, exact complement, preset $k$. Counters 73–74 are useful. |
| `verify_cp_w1_169.py:40,45,57–58,75–80` | A weaker margin, ceiling, max dominates one positive summand and is below their sum, hard-coded empty-list fallback 37. |
| `verify_cp_w1_170.py:39,53–54,67,81–86,97` | B factor recomposition, simple-root neighbor, fixed tower arithmetic. A repeated ceiling complement, definitions of $E$ and $D-1$. |
| `verify_cp_w1_171.py:23–24,36,44–47,54–60,64–72,75–77` | A scalar substitutions, fixed seed comparisons, redundant square bounds, positive powers and $f(1+e-1)=fe$. B line 44 checks 16 instead of the stated 48. |
| `verify_cp_w1_183.py:54,67–69,133,149,189` | A ordinary count dominates subset, $q$ chosen to fit, too few rows for inverse. B small central toys below the $q\ge4s$ theorem scale. |
| `verify_cp_w1_184.py:81–82,94–95,109,114–115` | A add one to matching array, first-coordinate definition and omitted positive terms. B actual endpoint ranks and second-coordinate check remain useful. |
| `verify_cp_w1_185.py:89–97,158–162,168–169,173` | A last digit consumes remainder, weaker lower bound, $7(s-1)\ne7$ after equality. B generated support check. |
| `verify_cp_w1_186.py:90–98,148–154,188–199` | A last quotient, unit perturbation, bit-length upper bound, equivalent 192–193, preset $b$, simple $s-1\le s$ and overshoot by definition. |
| `verify_cp_w1_187.py:35–44,48–49,59–61,68–77,80–82,154–156` | A max/ceiling, common $\gamma$ cancels, tiny unscaled RHS, floor successor, $H^u>H$, gain definition. B repeats the same helper label twice. |
| `verify_cp_w1_188.py:55,69–72,75–77,82,86–94` | A constant prefactor, `5*6**z<=2*6**z`, fixed root comparison, repeated weaker exponential, $L$ cancels, fixed small fake $G$, ceiling and power restatements. B switch samples use a surrogate floor. |
| `verify_cp_w1_189.py:49,87–88,92–98,120,122,134–136` | B stripped guard, ceiling and literal constant arithmetic. A repeats split valuations, substitutes $E$, $4k_b=128\mathcal C^{22}Y^2$ already exceeds 100 units, positive $B$ cancels, last inequality rearranged then tested at $C=0$. |

## 5. DO-NOT-REDO & KILL CRITERIA

Retain the 03:16Z qualifications. Repair the 189 base, spell out rectangular splitting and require signed, branch-sensitive controls before counting verifier evidence. Reject a proof that varies the auxiliary with the prime, moves a growing packet, loses the common kernel, divides by overlapping contact factors simultaneously, or charges only $j_0$ helper orders. Do not spend another referee pass on the retired cubic assembly. No edits to source, register or errata are part of this handoff.

### EE Feedback

* The requested EE query surfaced errata 388, 390 and 396 and the qualified 179, 181, 182 interface. The registry label alone would overstate the conclusion.
* EE warned of stale indexing. Following the pinned proof links exposed the surviving 131 and 136 dependencies and the damaged 189:64 base. Index those links with the 187–189 schedule.

### Read-only receipt

`python3 -B tools/land_result.py --preflight --files attacks/wave-23/preaudit_cp_w1_129_171_and_183_189.md` returned exit 0, `privacy_hits=0`, `whitespace_hits=0`, `wiki_ok=true`, all five prose buckets and YAML v2 keys true. Commit, publish and AWS sync skipped. The nonempty refutation field triggers an errata reminder about the verifier counterexample. No register or errata edit. Final file hash is detached to avoid self-reference.

```yaml
completion_record:
  proved: "All 45 optimized runs passed. An in-memory sign mutation survived 294 systems. The signed determinant follows from the two anchor cases."
  open_assumptions: "Tier-2 global tensor hypothesis over the specified enlarged field and independent review of upstream proofs. No new family credit."
  hunches: "Formalize the recurrence and the squarefree difference first. A different budget could evade the schedule lower bound."
  refuted: "Negating the anchor refutes the apparent sign coverage in 164. The paper identity survives."
  do_not_redo: "Skip the retired cubic transport. Retain the scalar Hermite and Witt normal-form inputs."
  research_leverage: "One horizontal cut and a budget quadratic in the mask weight explain the change in root index to 2s-2."
  audit_needed: "Blind independent review of the five listed interfaces after source and verifier repairs."
  next_attack: "Check the mixed jet corner and a helper wider than the target through the apex comparison."
  gate_c_delta: "0/6 anchors, 0/41 files"
  gate_d_delta: "0/6 anchors, 0/41 files"
```
