# W15R-06 · Disc and ψ heights on the first five multiples of an elliptic point

**Lane A · P0 · 5.6 Pro**  
Research pin `3cc066b08552bf5cc4bbd45bd9e70845c0efff7f`. Use the original *statements_only.tar* *(private archive)* attached to this session. SHA-256 `fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8`.

## 1. Rival hypotheses and predictions

Rival 1 proposes one three-pillar object for Diophantine size, arithmetic geometry and analytic cancellation. Rival 2 proposes a size-normalization or positivity theorem for Items 1–5 and separate mechanisms for Items 6–7 (absolute shtukas and the Stepanov proof). Record the following local predictions before computing. A verdict cuts only the realization whose mathematical prediction fails.

**Rival A — bounded comparison by disc lifting.** A single marked-disc object is invariant under this logarithmically étale cover up to a presentation-dependent constant. With the normalization below, it predicts $\sup_{n\ge1}|h_{\rm disc}(E,nP;\Delta_E)-h_\psi^0(nP)|<\infty$, including at dyadic and archimedean places. An unbounded signed excess in either direction cuts this realization of Rival 1 and specifies which comparison is affected.

**Rival B — degree normalization survives while a local lifting cost accumulates.** The log line pulls back, but optimal native charts need an independent positivity theorem. Test the stronger competing forecast $\sup_n(h_{\rm disc}-h_\psi^0)=+\infty$ from a defect in obtaining sufficiently large admissible upstairs discs at collisions. It predicts failure of the upper disc comparison on this presentation. A uniform lower bound on the product of lifted admissible radii sufficient for $h_{\rm disc}\le h_\psi^0+C$ cuts this accumulation mechanism. A separate divergence of $h_\psi^0-h_{\rm disc}$ has its own contract.

## 2. Exact mathematical bottleneck

**Archive-imposed.** For fixed $(E,Q;\Delta_E)$ the positive-genus arm of `Pair.DiscLe` uses every expansion and associated ideal, then a splitting field supporting all placewise disc witnesses and finite exceptions. For $g=1$ the monic pole window is $2,3,4$ and evaluations at the marks must also be integral/bounded. The polynomial-generator arm cannot apply to this genus-one function field. `discHeight` is an infimum. `WeilOfDiscs` is $w\le h+c$ for *every* admissible $h$, while `DiscsOfWeil` requires an actual `DiscLe` at $w+c$. Account for a possible unattained infimum by an explicit uniform enlargement when justified. Constants are fixed per presentation before the field and point vary.

**Self-imposed family.** On $E:y^2=x^3-2x$ take $P=(-1,1)$ and $f=x^2/2$. Downstairs fix $D=\{0,1,\infty\}$ and move the distinguished point $\lambda=f(Q)$ on $M_{0,4}$. Upstairs use the reduced **whole** inverse image $\Delta_E=E[2]$, of degree four, and mark $Q=nP$. The two comparison indices upstairs are `ForHeights 1 4` and `IsPsiHeight 1 5` when including the distinguished point. Downstairs they are `ForHeights 0 3` and `IsPsiHeight 0 4`. The two conjugate marks have $x=\pm\sqrt2$. Check degree four and ramification indices $(4)$, $(2,2)$ and $(4)$ above $0,1,\infty$, respectively. Show $P$ has infinite order and all rows are admissible. Log Riemann–Hurwitz gives $K_E(\Delta_E)=f^*K_{\mathbb P^1}(D)$ as line bundles. Specify metrics and a fixed presentation. With the pullback Weil representative $h_\psi^0(Q)=h([a:b])$ for $\lambda=a/b$ in lowest terms, the exact three-difference norm downstairs is $\log\max(|a|,|b|,|a-b|)$. Verify its relation to $h_\psi^0$ on these points. A Weil height class alone has no canonical numerical value.

For each $n=1,\ldots,5$, give $Q,\lambda$, the primitive triple, $df/\omega=2xy$ at $Q$, exact standard Weil height, and the *native* upstairs `discHeight` (or proved interval with exact endpoints). Use the restriction étale off $D$ to lift local discs, including valuations over 2 and primes of collision dividing $ab(a-b)$, and account for archimedean inverse branches. Translate to a parameter at $Q$ and give witnesses for the entire pole window, the marked values and common-field requirement. Derive the complementary extremal inequality as well. Generic étaleness and the product formula on $2xy$ alone do not optimize local radii. The downstairs height is an exact control for the computation.

**Native bounds that can be attacked from both ends.** Write $u=x(Q),v=y(Q)$ and $(X_T,Y_T)=T-Q$ in the original Weierstrass coordinates. The four $X_T$ are $u,-2/u,s+4/(u-s),-s+4/(u+s)$, with $s=\sqrt2$. In the standard translated parameter, every monic order-two witness comes from $\mu^2x+c$ by the pole filtration. Eliminate $c$ by subtracting marked evaluations. From $X_O-X_0$, $(X_+-X_-)/(2s)$ and $X_++X_--2X_0$, verify the projective vector
\[
F(u)=[u^4-4,\ u(u^2+2),\ 12u^2-8].
\]
All finite witness bounds are at most $\max(1,|1/(2s)|_w)$ after scaling by $\mu^2$, and the ordinary archimedean bound is at most 4. This gives the candidate native lower endpoint $\tfrac12\log H(F(u))-\tfrac74\log2$. Prove the expansion/span assertion, degree normalization and the absence of a base point in the degree-four homogenization. The resulting morphism tests a uniform `WeilOfDiscs` bound by the height machine.

For an opposite endpoint set $t=-x/y$ on the translated curve. Then $U=t^2x=(1+\sqrt{1+8t^4})/2$ and $U^2=U+2t^4$. The integral expansions $x,-y,x^2$ have pole orders $2,3,4$. Check their monic rescalings at every finite place with scale $d$ and every infinite place with scale $1/M$, where the starter clears the exact quadratic coefficients and bounds both real embeddings. This gives the candidate upper witness $\log(dM)$. Transport it to *every* allowed expansion by the rational leading parameter factor and the product formula. To make this uniform, use instead the reciprocal of $\max_T(1,|X_T|_w^{1/2},|Y_T|_w^{1/3})$, with a factor $1/2$ at infinity. Adjoining finitely many roots allows these scales in one field for a given $Q$. Compare the sum of local maxima with the sum of the four ordinary point heights at $Q-T$. Determine whether torsion translation and $f^*O(1)$ give a uniform `DiscsOfWeil` witness. Exact extremality still requires optimizing all admissible charts.

For all $n$ aim for a uniform comparison or a sequence with proved diverging lower bounds, for instance multiples tending $p$-adically to a torsion mark with all other local terms controlled. One fixed $n$ may refute a proposed numerical constant. Five values cannot refute the existence of *some* constant. A failure of this lifting procedure need not refute a literal archive comparison.

## 3. Pure-Mathematical Filter Rule

Cut a route only on a contradiction, an explicit counterexample, or a proved obstruction with stated hypotheses. Mathlib coverage, formalization time and unsuccessful searches carry no mathematical weight.

## 4. Executable Python 3.12 + SymPy starter

Author preflight ran this exact block in CPython 3.12.12 with SymPy 1.14.0 in 0.397 s including startup and imports (exit 0, 0 stderr bytes).

```python
from math import gcd, lcm
from sympy import Rational as R, ceiling, expand, factorint, integer_nthroot, radsimp, sqrt

P = (R(-1), R(1))
def add(Q, S):
    if Q is None:
        return S
    x, y = Q
    u, v = S
    if x == u and y == -v:
        return None
    slope = (3*x*x-2)/(2*y) if Q == S else (v-y)/(u-x)
    X = slope*slope-x-u
    return X, slope*(x-X)-y

def native_endpoints(u,v):
    A,B = int(u.p),int(u.q)
    vector = [A**4-4*B**4, A*B*(A**2+2*B**2), (12*A**2-8*B**2)*B**2]
    H = max(map(abs,vector)) // gcd(*vector)
    s = sqrt(2)
    coords = [(u,-v)]
    for e in (R(0),s,-s):
        k = 3*e**2-2
        coords.append((e + k/(u-e), k*v/(u-e)**2))
    Xo,X0,Xp,Xm = [X for X,Y in coords]
    observed = (Xo-X0, (Xp-Xm)/(2*s), Xp+Xm-2*X0)
    scale = B**4*u*(u*u-2)
    assert all(expand(radsimp(scale*value-target)) == 0
               for value,target in zip(observed,vector))
    d,M = 1,2
    constraints = []
    for X,Y in coords:
        assert expand(radsimp(Y**2-X**3+2*X)) == 0
        for coord,power in ((X,2),(Y,3)):
            coord = expand(radsimp(coord))
            a,b = coord.coeff(s,0), coord.coeff(s,1)
            assert expand(a+b*s-coord) == 0
            constraints.append((a,b,power))
            denominator = lcm(int(a.q),int(b.q))
            for prime, exponent in factorint(denominator).items():
                d = lcm(d,int(prime)**((exponent+power-1)//power))
            bound = int(ceiling(abs(a)+2*abs(b)))
            root, exact = integer_nthroot(bound,power)
            M = max(M,int(root)+(not exact))
    for a,b,power in constraints:
        assert (d**power*a).q == (d**power*b).q == 1
        assert abs(a)+2*abs(b) <= M**power
    assert H**2 <= 2**7*(d*M)**4
    return H,d,M

Q = None
for n in range(1, 6):
    Q = add(Q, P)
    x, y = Q
    assert y*y == x**3-2*x and x*y != 0
    lam = x*x/2
    a, b = int(lam.p), int(lam.q)
    assert gcd(a,b) == 1 and a != b and a > 0 and b > 0
    height_arg = max(abs(a), abs(b), abs(a-b))
    assert height_arg == max(a,b)
    if n == 2:
        assert (x,y,lam) == (R(9,4), -R(21,8), R(81,32))
        assert (b,a-b,a) == (32,49,81)
    primes = sorted(factorint(abs(a*b*(a-b))))
    print(n, Q, lam, (b,a-b,a), "log height argument", height_arg,
          "df/omega", 2*x*y, "collision primes", primes,
          "native endpoint data (H,d,M)", native_endpoints(x,y))
```

## 5. Exact archive line citations

`SharpMordellConjecture.lean:25-27` gives the root-difference observable. `SharpMordellConjecture.lean:178-193` gives every placewise and splitting clause. `SharpMordellConjecture.lean:294-295` fixes expansions. `SharpMordellConjecture.lean:332-350` fixes pairs, degrees and polynomial generators. `SharpMordellConjecture.lean:604-614` supplies height presentations and their normalization. `SharpMordellConjecture.lean:638-651` states both directions. `SharpMordellConjecture.lean:727-733` and `SharpMordellConjecture.lean:759-764` distinguish the infimum and GLB claims.

Citations are inclusive lines of the named TAR members under `statements_only/`. All 41/41 member payloads match Git at the research pin. Dispatch privacy scan returned 0 hits.

## 6. Decisive output contract

Return the five-row exact-height table with separate columns for the image, the chosen Weil metric, native lower bound and native upper witness. Identify any open endpoint by a specific missing extremal chart or comparison. Give separate verdicts for each direction on this family and for extrapolation to the archive quantifiers. A proof of $\sup_n(h_{\rm disc}-h_\psi^0)=\infty$ with the presentation comparison verified falsifies `DiscsOfWeil` there. Reversing the sign tests `WeilOfDiscs`.

Label each claim **PROVED** (quantified proof), **COMPUTED** (exact inputs and finite range), **REFUTED** (counterexample or obstruction) or **OPEN** (first missing implication). End with the surviving prediction, the cut, and the explicit falsifier.
