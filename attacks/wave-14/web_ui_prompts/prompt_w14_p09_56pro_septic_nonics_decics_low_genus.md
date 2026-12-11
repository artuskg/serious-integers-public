# W14-P09 · Normalization genus zero through three on the Fermat septic in degrees nine and ten

Use the attached statements-only TAR at `b10e530`. Inclusive line references use the member basenames.

Pure-Mathematical Filter Rule. Only mathematical contradictions, explicit counterexamples and proved obstructions count against a construction. Missing library results, formalization effort and elapsed time have no bearing on its mathematical validity.

Work over $\overline{\mathbb Q}$ on the surface $X_7:\sum x_i^7=0$ with hyperplane class $H$, $H^2=7$ and $K=3H$. Here $d=H\cdot D$ measures **image degree**. For integral curves in degrees 9 and 10 decide existence for each normalization genus $g=0,1,2,3$. Determine the sharp minimum for each of $g=0,1,2$ only to the extent that existence and all smaller degrees are decided. A surviving septic or octic possibility must stay in the interval for that minimum. The genus-three comparison already has smooth plane quartics. The number-field height target providing context has exponent $N=7$. `FourTermEquation.lean:22-35`.

Use the characteristic-zero degree-six census. There are 147 lines, no integral curves of degrees 2,3,5, 343 smooth plane quartics, and in degree six 147 plane-pencil classes and 1,029 smooth nonplanar canonical curves. Module 83 checks the Gram rank, integral reconstruction and explicit class/curve certificates. The global exhaustion also uses an independent incidence enumeration and geometric arguments. The 147 lines have equations $x_i=-\zeta^a x_j,\ x_k=-\zeta^b x_l$ for each partition of four indices into two pairs and $a,b\bmod 7$. They generate the saturated rank-91 Néron–Severi lattice. This gives reproducible input without an external lattice file.

1. For both degrees enumerate the appropriate cosets of $H^\perp$ using $7D-dH$ with $(7D-dH)^2=49D^2-7d^2$. Use $D^2=2p_a-2-3d$ and the space Castelnuovo bound. Track $p_a-g=\sum\delta_P$ independently. Give the glue/residue condition, search bounds, exact arithmetic, orbit representatives, excluded classes and counts sufficient for someone else to replay any claimed exhaustion. Require nonnegative intersections with each distinct irreducible curve used in the sieve. A numerical class requires an additional effectivity and irreducibility argument.
2. On a containing quadric the residual has degree 5 or 4. For each smooth bidegree, cone and reducible quadric, use liaison, the known quartics and lines and all reducible or nonreduced possibilities. For cubics the residual degrees are 12 and 11. Use the Picard lattice of a smooth cubic or an explicit resolution on singular cubics; record where the surface hypotheses enter. Use Hilbert functions to decide when degree ≥4 for a minimal containing surface is still possible. A candidate arithmetic genus requiring many singularities must produce those singularities or a bound on them.
3. Test a log Bogomolov–Miyaoka–Yau or other slope obstruction on the pair $(X_7,D)$, stating characteristic, resolution corrections, permitted singularities and positivity of the log canonical class. Here $K^2=63$, $c_2=189$. The archive BMY is about arithmetic **models of curves** and is a different input. See `BogomolovMiyaokaYau.lean:280-288`. If the slope is too weak, compute a surviving numerical example. Give a parametrization/normalization map or a geometric exclusion for at least one previously untreated stratum.

## Python 3.12 + SymPy starter

```python
from sympy import Integer
for d in (9,10):
    ceiling = (d-2)**2//4
    for pa in range(ceiling+1):
        square = 2*pa-2-3*d
        norm = 7*d*d-49*square
        assert norm > 0 and norm % 49 == (7*d*d)%49
    for a in (2,3):
        dr = 7*a-d
        shift = Integer(a+3)*(d-dr)/2
        assert shift.is_integer
        print("image, container, residual, pa(D)-pa(R)",d,a,dr,shift)
    print("arithmetic genus window",0,ceiling,"normalization targets",list(range(4)))
```

Return an eight-cell degree/genus verdict table and, separately, the minimum-degree intervals. State exactly which plane, quadric, cubic and higher-surface strata are covered by each certificate.

Give each substantive claim a verdict. PROVED requires a deduction with its hypotheses. COMPUTED requires reproducible finite evidence with its domain. REFUTED requires a counterexample or contradiction to a precisely stated claim. OPEN identifies the missing mathematical assertion.
