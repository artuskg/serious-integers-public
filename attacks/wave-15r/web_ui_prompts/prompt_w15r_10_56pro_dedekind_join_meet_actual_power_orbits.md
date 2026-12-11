# W15R-10 · Can join–meet functoriality save a power on the signed degree-one sum?

**Lane C · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — actual power orbits retain cheap signed information.** Restricting interpolation to realized Frobenius powers removes the uniform tube requirement. An oriented, join–meet-functorial auxiliary section should retain a nonzero signed degree-one output after quotienting by the annihilator. It predicts fixed $\delta>0$ and $|S(X)|\ll X^{1-\delta}$ for all sufficiently large $X$. A carrier factoring through rational permutation traces, or entirely through the vanishing ideal of the actual orbits, cuts that realization of Rival 1.

**Rival B — the effective Dedekind quotient and orientation are separate.** Every join–meet virtual permutation character takes the same value on the two generator classes of an order-five subgroup. The exact-orbit annihilator gives arbitrarily cheap vanishing with zero signed readout. This predicts equal quotient traces at $g,g^2$ even though the oriented labels are opposite. A natural signed map and a proven, costed gain on the surviving quotient producing an all-$X$ power saving cut this obstruction as an explanation of the enriched construction.

## 2. Exact mathematical bottleneck

**Archive-imposed.** In a common finite Galois closure with group $G$, put $\pi=\mathbb C[G]$ with commuting left and right actions. Right $H$-invariants are functions on $G/H$ as a left $G$-module. For subgroups $H,H'$ set $J=\langle H,H'\rangle$ and $I=H\cap H'$. The compositum of fixed fields corresponds to $I$ and the intersection to $J$. Prove exactness of
\[
0\longrightarrow\pi^J\xrightarrow{a\mapsto(a,-a)}
\pi^H\oplus\pi^{H'}\xrightarrow{(a,b)\mapsto a+b}\pi^I
\longrightarrow W\longrightarrow0 .
\]
Identify the Artin factor of the effective $W$ with $\zeta_{K M}\zeta_{K\cap M}/(\zeta_K\zeta_M)$ on $\Re s>1$, including the exactness used after taking inertia invariants. The archive asks for an entire extension. A character identity gives no zero-free strip or signed prime estimate.

**Self-imposed.** Work with $h(T)=T^5-T^4-18T^3-15T^2+13T+3$ of discriminant $41959^2$. Fix orientation with the square root $+41959$. Certify the $A_5$ closure using irreducibility at 2 and factor degrees $(1,1,3)$ at 3. At an unramified inert prime compute the ordered Vandermonde of the Frobenius orbit divided by $41959$. At odd $p$ it gives the sign modulo $p$. At 2 use arithmetic modulo four. Write $s(g)=1_{5A}(g)-1_{5B}(g)$, positive for the chosen orientation. For a five-cycle the actual powers have tags $(s,-s,-s,s,0)$ periodically. Other classes have tag zero. Account for the ramified prime separately and exclude it from $S(X)=\sum_{p\le X,\ p\ne41959}s(\mathrm{Frob}_p)\log p$.

On $G=A_5$ take different point stabilizers $H,H'\simeq A_4$. Compute $W$ on ordered pairs of distinct letters and test $g,g^2$. Determine which orientation data survives all join/meet maps and arbitrary restriction $g\mapsto g^f$. Interpolate **only the actual orbits**. Do not impose vanishing on all integral lifts or charge the resulting $d\binom{m+1}{2}$ by assumption. Work in the evaluation quotient on the actual values. If differentiating in an auxiliary variable, state exactly which direction and orders are observed. The monic $(T^3-T)^m$ has coefficient $\ell^1$-norm $2^m$ and vanishes to order $m$ at all three tags. Test both its cost and its signed output there. A genuine saving requires a nonzero surviving class (or an explicit distinguishing non-scalar readout), integral interpolation costs, archimedean height and the bridge to $\log p$ at degree one.

Separate the signed prime-degree-one sum from terms with norm $p^j$, $j\ge2$, already bounded at square-root scale for bounded tags. A sign table below a cutoff, qualitative Chebotarev, and $o(X)$ alone cannot establish any fixed $\delta>0$.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.216 s including startup and imports (exit 0, 0 stderr bytes).

```python
from itertools import combinations
from math import prod
from sympy import Matrix, Poly, Rational, ZZ, discriminant, expand, primerange, symbols

T = symbols("T")
h = T**5-T**4-18*T**3-15*T**2+13*T+3
assert discriminant(h,T) == 41959**2
def power(a,n,f):
    v = a**0
    while n:
        if n % 2:
            v = (v*a).rem(f)
        a = (a*a).rem(f)
        n //= 2
    return v

def vand(orbit, reduce):
    out = orbit[0]**0
    for a,b in combinations(orbit,2):
        out = reduce(out*(a-b))
    return out

integer_h = Poly(h,T,domain=ZZ)
phi = Poly(T*T+2*T+2,T,domain=ZZ)
red4 = lambda a: a.rem(integer_h).trunc(4)
orbit = [Poly(T,T,domain=ZZ)]
assert red4(integer_h.compose(phi)).is_zero
for _ in range(4):
    orbit.append(red4(orbit[-1].compose(phi)))
assert red4(orbit[-1].compose(phi)) == orbit[0] and vand(orbit,red4).is_one
assert (-41959) % 4 == 1 and Poly(h,T,modulus=2).is_irreducible
f3 = Poly(h,T,modulus=3)
roots3 = [a for a in range(3) if int(f3.eval(a)) % 3 == 0]
assert len(roots3) == 2 and f3.gcd(f3.diff()).degree() == 0
for a in roots3:
    f3 = f3.exquo(Poly(T-a,T,modulus=3))
assert f3.degree() == 3 and f3.is_irreducible
signs = {2: -1}
for p in primerange(3,60):
    f, root = Poly(h,T,modulus=p), Poly(T,T,modulus=p)
    if not f.is_irreducible:
        signs[p] = 0
        continue
    orbit = [root]
    for _ in range(4):
        orbit.append(power(orbit[-1],p,f))
    assert len(set(orbit)) == 5 and power(orbit[-1],p,f) == root
    tags = []
    for j in range(1,6):
        value = vand([orbit[k*j % 5] for k in range(5)],lambda a: a.rem(f))
        assert value.degree() <= 0
        z = int(value.nth(0))*pow(41959,-1,p) % p
        tags.append({0:0, 1:1, p-1:-1}[z])
    s = signs[p] = tags[0]
    assert tags == [s,-s,-s,s,0]
assert [signs[p] for p in (5,7,11)] == [-1,1,-1]
pairs = [(a,b) for a in range(5) for b in range(5) if a != b]
inc = Matrix([[int(a==j) for j in range(5)]+[int(b==j) for j in range(5)] for a,b in pairs])
assert len(pairs)-inc.rank() == 11
for j in (1,2):
    fixed = sum((v+j)%5 == v for v in range(5))
    assert fixed*(fixed-1)-2*fixed+1 == 1
# T has signed evaluation 2 on the two oriented tags, while all D^m evaluate to 0.
assert (T.subs(T,1)-T.subs(T,-1)) == 2
for m in (1,2,4):
    P = Poly(expand((T**3-T)**m),T)
    assert sum(map(abs,P.all_coeffs())) == 2**m
    for j in range(m):
        assert all(P.as_expr().diff(T,j).subs(T,b)==0 for b in (-1,0,1))
print("signed S(59) = log of", Rational(prod(p for p,s in signs.items() if s==1),
                                        prod(p for p,s in signs.items() if s==-1)))
```

## 5. Exact archive line citations

`DedekindConjecture.lean:10-24` gives the ordinary quotient, join–meet quotient, and requested entire witnesses. `ArtinHolomorphy.lean:27-40` and `ArtinHolomorphy.lean:42-51` give inertia, residue Frobenius and the Euler product. `ExtendedRiemannHypothesis.lean:8-14` fixes the distinct archive zero target. The signed degree-one estimate is a sharper discriminator for this experiment.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Return the exact representation sequence, the oriented finite-prime table, an actual-orbit carrier with the annihilator tested, and an all-$X$ verdict for $S(X)$. State the exponent, sign, dependence on the fixed field, and the first missing global inequality if open. A nonzero polynomial with identically zero signed evaluation falsifies any rule counting its vanishing as signed gain. Equal $W$-traces at $g,g^2$ falsify recovery from that permutation character. Neither alone disproves a power saving for the field.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
