# Mining index — independent entry points

Ranked by expected reuse, not by proximity to a proof of the archive. Each § points to a complete `H/S/M/R/P` block in `LAB_NOTEBOOK.md`; B/A numbers refer to `FINAL_REPORT.md`. Run `uv run --offline --with sympy python3 -B scripts/<name>.py` here. The input is never extracted. No assumptions of priority or of a successful transfer to other groups.

## 1. One tame degree-two probe reads an entire ramification multiset — proved

**Object.** `T(F)=tors coker(Sym² L₁(F)→L₂(F))` on the separated ternary tails of §17. Take elementary lengths l over a ramified quadratic, compute `k=ceil(l/(2e))`, `h=2ek−l`, and `J=0` if h=0 else `floor((3h−1)/2)`. These are thickness and half-Swan over the *original* field. No labels required. Independent of linear disjointness of splitting fields.

**Sharp test.** Over `π³=3`, constants 1 and `1+π` give original length 2 in both cases and lifted lengths **5,4**. The information was absent before the extra probe. The multiplier is read in the saturation of the generic image; do not include the hyperelliptic odd complement. `wild.py`, `referee.py`, `multitail.py`; §§08,17,18; B1. **Attack R-W** with a ramified orbit of centres, not the rescalable 0,9 pair. An indistinguishable pair would refute unrestricted decoding.

## 2. The quintic-to-Gram obstruction without a line hypothesis — proved implication

**Object.** `M=[T_n(f) T_n(g)]`, lower triangular jets at 2 scaled by `R=ceil√n` of `s(s−1)Λζ` and `Λ_U`, U the everywhere-unramified quadratic factor of F₁₂/F₆. The reciprocal distance of row 1 from rows 2…n is β. The normalized nth-root limit equals the reciprocal distance to the nearest common zero. Ordinary Dedekind failure forces a positive rate. Work directly with the arithmetic array rather than estimating unknown zeros.

**Input economy.** Prime-power trace `(2−13r+8r²−r³)/2` depends just on quintic root counts; at P use 2. Completed theta tails need through `P² n⁴` asymptotically, not an infinite oracle. No entire nonabelian factor is assumed. **Attack R-J:** a fixed saving below half n log n in log β along a subsequence. Do not replace by a boundary modulus test (rank 8 below). `groups.py`, `chars.py`, `jets.py`, `shells.py`; §§09–11; B6.

## 3. Minimal fixed geometry through a correspondence, not a moving Belyi map — proved

**Object.** `C_a ← Y → D`, left connected finite étale, right nonconstant, D fixed hyperbolic. At the geometric generic parameter degree four on the left is necessary and sufficient. Equality forces the five fixed labels and 3,1,1 column multiplicities in a rank-two binary parity code. The trace-pencil proof is portable: no fixed Jacobian factor, small linear systems, divisibility of every local index, then rigidity of the intermediate involution. A special point or a ramified projection is not covered by the lower bound.

**Surprise.** Singletons 0,3 alone give two quotient j-values 1728. The fixed sextic is `v²=3(u²−1)(2u²+1)(u²+2)`; its image in E₁² has adjacent abscissae. Seek a discriminant-only upper bound on the abscissae in their supporting twists. `anchors.py`, `trace.py`; §§04,07,07b; B3.

## 4. A tunable one-slope Frey test via an Eisenstein cube — proved implication

**Object.** `27[v(u−v)(u−2v)]²+[u(u−3v)(2u−3v)]²=4(u²−3uv+3v²)³`. Quotient the Frey by (0,0) so the real-definite cube occurs with exponent four in Δ. Balanced slack survives every real cusp. **Attack R-F** just at `s=13/2`, margin 1/4; the elementary abc alternative is 13/12, margin 1/24. For arbitrary fields use the degree-36 j-height, not the totally real discriminant proof. The input high quality did not force low five-label parity cost. `frey.py`, `anchors.py`, `collision.py`; §§05,06,15; B5.

## 5. Pin a wild stable Hodge scale by a residual trace — proved

**Object.** Invariant reference lattice with irreducible reduction plus a primitive trace from a good elliptic quotient. Residual irreducibility fixes homothety, and `1+σ*` nonzero mod the maximal ideal fixes scale even at 2. Bolza yields `O·2η + O·√2(x−1)η` and elementary valuations (0,1) for the elliptic legs, not saturation. Both legs have j=8000; do not identify them with E₁. **Next:** compute the specified one-factor logarithmic norm from the residual directions `T²+T+1=0` of §14, rather than attributing 11/8 to this stable-lattice argument. `bolza.py`; §14; B2.

## 6. Directed order imbalances for the binary group — proved sufficient system

**Object.** Use `p→q` for the jet target `(p,p′;q)`. Write u,v,g,h for monomial completions of `X+Y+Z,X′+Y+Z,Y+Z,Z` in dimensions `2,2′,4s,6`. Test `u→v, v→u, h²u→gv, h²v→gu, g³→huv`. Each row has a deletion witness against the other four plus the four stated monomial inequalities. This allows arbitrarily high fully shared multiplicities; it is not blanket simplicity. **Next:** independently attack one non-symmetric direction and the shared column phases. Actual lifted Frobenius data are necessary. `chars.py`, `spin.py`, `jets.py`; §§09,11,12; B6.

## 7. One bit per collision for two simultaneous elliptic twists — proof with explicit background input

**Object.** At labels 0,1,2,3 the nonzero parity columns are `(1,0),(1,1),(1,1),(0,1)`; every one of ten transports pays the identical normalized tame cost. For D₀ as in B4, simultaneous twist rank ≤`4D₀+2m₁+4m₂`. Weighting occupied support patterns rather than counting independent square classes gives a product `(1+B²)^{|S₁|}(1+B⁴)^{|S₂|}` with the fixed-subvariety rank bound. **Next:** target the number of *occupied* patterns, or uniform ranks on that sparse subset. Do not conclude degree-only uniformity from the current product. `collision.py`, `wild.py`; §§08b,15; B4.

## 8. Exact two-entry obstruction to scalar boundary methods — proved

**Object.** For one scale R, `f=1−Rz`, `g±=(1±Rz)(1∓z/R)`. The g boundary moduli agree identically. The finite row Gramians differ just in entries (0,1),(1,0), yet one jet inverse is bounded and the other costs ≥`R^{n−1}/2`. Use this adversarial model for any scalar-symbol or circulant shortcut. It does not rule out estimates using genuine arithmetic cross-phase data. `boundary.py`, `referee.py`; §13; B6.

## 9. Two rapid filters for proposed transfers — proofs and diagnostics

**Tangent.** The index of the nonradial derivative is governed by three minors, not by the number of available directions. The aggregate log-velocity test is abc-strength; individual subpower velocities are actually false along `1+p` in suitable progressions. `packets.py`, `referee.py`; §§02,16. **Spectral.** The `n^{3/2}` sampler avoids frequency aliases and records the positive excess `m(m−1)` even for negative residues. Without a genuine arithmetic upper bound it is a simplicity-strength diagnostic; it does not prove ERH or positivity. `shells.py`; §10. The actual line-free target is rank 2 above.
