"""Exact certificates for elliptic Parshin covers and abelian stabilization."""
import argparse
import hashlib
import io
import math
import tarfile
import time
from pathlib import Path

import sympy as sp


ROOT = Path(__file__).resolve().parents[2]
ARCHIVE = ROOT / "attacks/wave-15r/statements_only.tar"
DIGEST = "fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8"
TREE = "8c3d5478ea29beb686fda26c93088e09b2f1e045"
Q = sp.Rational


class Failure(Exception):
    """A named certificate rejected its input."""


def require(condition, label):
    if not condition:
        raise Failure(label)


def git_digest(kind, data):
    header = f"{kind} {len(data)}\0".encode()
    return hashlib.sha1(header + data).digest()


def read_archive(raw):
    require(len(raw) == 346624 and hashlib.sha256(raw).hexdigest() == DIGEST, "archive")
    blobs = {}
    with tarfile.open(fileobj=io.BytesIO(raw), mode="r:") as stream:
        for member in stream:
            if member.isdir():
                require(member.name == "statements_only", "tree")
                continue
            prefix, name = member.name.split("/", 1)
            require(member.isfile() and prefix == "statements_only" and "/" not in name
                    and name.endswith(".lean") and name not in blobs, "tree")
            blobs[name] = stream.extractfile(member).read()
    check_tree(blobs)
    return blobs


def check_tree(blobs):
    entries = [b"100644 " + name.encode() + b"\0" + git_digest("blob", data)
               for name, data in sorted(blobs.items())]
    require(len(entries) == 41 and git_digest("tree", b"".join(entries)).hex() == TREE, "tree")


def source_rows(source):
    rows = source.splitlines()
    bindings = {
        164: "‖∑ j, c j * q.1.2 j‖ₑ ^ (2 / m : ℝ) ∂(a • volume)",
        167: "∏ k, integral C a σ m s t (γ k) ^ (m / 2 : ℝ)",
        187: "Real.log (wedgeIndex (𝓞 E) ξ) - ∑ σ : E →+* ℂ, Real.log (wedgeNorm C a σ m s t).toReal",
        245: "if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)",
        248: "(1 / q.1.2 : ℝ)",
        251: "q.1.2 * Real.log (Ideal.absNorm P.asIdeal)",
        283: "κ = detDegree C' 2 ξ₂ s₂ t₂ / finrank F E - detDegree C' 2 ξ₁ s₁ t₁ / finrank F E → δ = nodeSum f / finrank F E",
        285: "κ ≤ (2 * g - 2 + ε) * Δ + (1 + ε) * ∑ᶠ l, (min ((2 * g - 2 : ℕ) : ℕ∞) (3 * nu C l)).toNat * N l + A",
        286: "δ ≤ (4 * g + 2 + ε) * (Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), N l) + A",
        287: "κ ≤ (2 * g - 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), (tau C l + ε) * N l + A",
        288: "δ ≤ (4 * g + 2 + ε) * Δ + ∑ᶠ (l) (_ : nu C l ≠ 0), ((2 * g + 1) / (g - 1) * tau C l + ε) * N l + A",
        313: "∀ (g d n : ℕ) (ε : ℝ), 2 ≤ g → 1 / (n + 1) ≤ ε →",
    }
    for line, expression in bindings.items():
        require(expression in rows[line - 1], f"source-{line}")


def rho(g, s):
    G = g - 1
    return 3 * s if 3 * s <= G else 2 * G - Q(G * G, 3) / s


def compose(left, right):
    return tuple(left[i] for i in right)


def inverse(perm):
    return tuple(perm.index(i) for i in range(len(perm)))


def check_groups(reflection_sign=-1):
    x, A, B = sp.symbols("x A B", nonzero=True)
    cubic = x * (x**2 + A*x + B)
    require(sp.cancel(cubic.subs(x, B/x) - B**2*cubic/x**4) == 0, "isogeny")
    for m, r in [(3, 3), (4, 2)]:
        identity = tuple(range(m))
        rotate = tuple((i+1) % m for i in identity)
        reflect = tuple((reflection_sign*i) % m for i in identity)
        elements = {identity}
        frontier = [identity]
        while frontier:
            point = frontier.pop()
            for generator in (rotate, reflect):
                new = compose(point, generator)
                if new not in elements:
                    elements.add(new)
                    frontier.append(new)
        require(len(elements) == 2*m, "group")
        comm = compose(compose(rotate, reflect), compose(inverse(rotate), inverse(reflect)))
        require(comm == compose(rotate, rotate), "group")
        # Regular permutation on the geometric sheets, not the polygon action.
        pending = set(elements)
        orbit_lengths = []
        while pending:
            item = next(iter(pending))
            length = 0
            while item in pending:
                pending.remove(item)
                length += 1
                item = compose(comm, item)
            orbit_lengths.append(length)
        require(len(orbit_lengths) == 2*m//r and set(orbit_lengths) == {r}, "group")
        require(1 + Q(2*m - len(orbit_lengths), 2) == 3, "group")


def check_budgets(genus_weight=2, additive_correction=0):
    G, M, n, e, x, s = sp.symbols("G M n e x s", positive=True)
    L = genus_weight * G
    qform = L*(1-x) + 3*s*x**2
    require(sp.factor(qform.subs(x, G/(3*s)) - (L-G**2/(3*s))) == 0, "genus")
    require(sp.factor(3*s - (L-G**2/(3*s)) - (3*s-G)**2/(3*s)) == 0, "genus")
    low = L*(1-1/e) + 3*M/(e**2*n)
    require(sp.factor(low - (L-G**2*n/(3*M)) - (G*e*n-3*M)**2/(3*M*e**2*n)) == 0, "genus")
    require(sp.cancel((4*(G+1)+2)*G/(2*(G+1)+1) - L) == 0, "genus")
    r = sp.symbols("r", positive=True)
    geom_L = M*(1-1/r)
    Kj = M*(1-1/r**2)/12
    def affine(k):
        return geom_L - (geom_L/2)**2*k/(3*M)
    require(sp.factor(affine(2)/(6*Kj) - (5*r+1)/(3*(r+1))) == 0, "slope")
    require(sp.factor(affine(1)/Kj - (11*r+1)/(r+1)) == 0, "slope")
    for m, inertia, abc, szpiro in [(3, 3, Q(4,3), Q(17,2)), (4, 2, Q(11,9), Q(23,3))]:
        deg = Kj.subs({M: 2*m, r: inertia})
        for k, expected, height in [(1, szpiro, deg), (2, abc, 6*deg)]:
            top_index = 2*m//math.gcd(2*m, k)
            for index in sp.divisors(top_index):
                weight = 4*(1-Q(1,index)) + rho(3, Q(2*m,index*k))/index
                require(weight/height == expected, "slope")
        for d in (0, 2, 3, 4, 6, 8, 9, 10):
            reduced = d-6 if d >= 6 else d
            index = 12//math.gcd(12, reduced)
            cost = d + additive_correction + 4*(1-Q(1,index))/deg
            require(cost <= (0 if d == 0 else 2*szpiro), "additive")
        require(6+szpiro <= 2*szpiro, "additive")
    for d in (0, 2, 3, 4, 6, 8, 9, 10):
        index = 12//math.gcd(12, d-6 if d >= 6 else d)
        room = sp.expand(2*(11*r+1) - d*(r+1) - 12*r*(1-Q(1,index)))
        require(room.subs(r,2) >= 0 and room.diff(r) >= 0, "dihedral-tower")
    m = sp.symbols("m", positive=True)
    for divisor in (1, 2):
        tower_L = 2*(m-divisor)
        tower_K = tower_L*(1+divisor/m)/12
        for pole, scale, expected in [(2, 6, 2), (1, 1, 12)]:
            charge = tower_L - pole*(tower_L-3)/(2*m)
            require(sp.limit(charge/(scale*tower_K),m,sp.oo) == expected, "dihedral-tower")
    # Orbifold Chern calculation with one arbitrary cusp contribution.
    K, base, L = sp.symbols("K base L")
    euler = L*base + L*(1-x) + s*x**2
    square = K + 2*L*(base + 1-x)
    require(sp.expand(3*euler-square - (L*base + L*(1-x) + 3*s*x**2 - K)) == 0, "orbifold")


def check_joint(coefficient=Q(19,12)):
    a, c, z = sp.symbols("a c z")
    unity = z**2+z+1
    D = a*a-a*c+c*c
    require(sp.rem((a+z*c)*(a+z**2*c)-D, unity, z) == 0, "cusp-norm")
    require(sp.rem(z**2*(a+z**2*c)-(z**2*a+z*c), unity, z) == 0, "cusp-norm")
    require(sp.expand(D-3*c*c/4-(a-c/2)**2) == 0, "cusp-norm")
    def W(k):
        e = 6//math.gcd(6, k)
        return 2*(1-Q(1,e))+rho(2, Q(6,e*k))/e
    def S(k):
        return rho(2, Q(3,2*k))
    require((S(3)+W(3))/2 == coefficient and W(1) == Q(35,18), "joint")
    require(5-2*coefficient == Q(11,6) and W(1)-(5-2*coefficient) == Q(1,9), "joint")
    require(W(1)/(5-2*coefficient) == Q(35,33), "joint")
    eps, D, X, b = sp.symbols("eps D X b", positive=True)
    require(sp.limit(1/(1/(1+eps)-Q(5,6)),eps,0) == 6, "sharp-targets")
    require(6*Q(2,3)+8 == 6*Q(1,3)+10 == 6*Q(1,2)+9 == 12, "sharp-targets")
    frey = X*(X-a)*(X+b)
    require(sp.factor(sp.discriminant(frey,X)-a**2*b**2*(a+b)**2) == 0, "ordinary-szpiro")
    require(sp.limit(6*D/(D+1),D,sp.oo) == 6, "ordinary-szpiro")


def check_descent(interpolation_power=2, loss_factor=2):
    X = sp.Symbol("X")
    u = sp.symbols("u:3")
    z = sp.symbols("z:3")
    P = sp.prod(X-a for a in u)
    R = sum(z[i]*sp.prod(X-u[j] for j in range(3) if i != j) for i in range(3))
    der = P.diff(X)
    for i in range(3):
        require(sp.expand(R.subs(X,u[i])-z[i]*der.subs(X,u[i])) == 0, "interpolation")
    # Check each coefficient of the differentiated identity, keeping X fixed
    # in coefficient derivatives and substituting u[0] only afterwards.
    sub = {X: u[0]}
    D = der.subs(sub)
    for t in (*u, *z):
        right = (D*(R.diff(t)-z[0]*der.diff(t)).subs(sub)
                 - (R.diff(X)-z[0]*der.diff(X)).subs(sub)*P.diff(t).subs(sub))
        require(sp.expand(D**interpolation_power*int(t == z[0])-right) == 0, "interpolation")
    q, g, n, N = sp.symbols("q g n N", positive=True)
    power = n + loss_factor*g*n*(q-1)*N
    require(sp.expand(2*g*n*(q-1)-(power-n)/N) == 0, "retained-budget")


def finite_frobenius(coeffs, p):
    x = sp.Symbol("x")
    f = sp.Poly.from_list(coeffs, x, modulus=p)
    require(f.is_sqf and coeffs[0] == 1, "good-reduction")
    nr = next(a for a in range(2,p) if pow(a,(p-1)//2,p) == p-1)
    def character(a):
        if a % p == 0:
            return 0
        return 1 if pow(a % p,(p-1)//2,p) == 1 else -1
    def evaluate(real, imag):
        a, b = 0, 0
        for c in coeffs:
            a, b = (a*real+nr*b*imag+c) % p, (a*imag+b*real) % p
        return a, b
    # A monic sextic has two rational points at infinity; a quintic has one.
    base = -int(f.degree() % 2 == 0)
    tr1 = base - sum(character(evaluate(i,0)[0]) for i in range(p))
    tr2 = base
    for i in range(p):
        for j in range(p):
            a, b = evaluate(i,j)
            tr2 -= character(a*a-nr*b*b)
    return sp.Poly(x**4-tr1*x**3+Q(tr1**2-tr2,2)*x**2-p*tr1*x+p**2, x)


def check_examples_frobenius(curve_shift=0):
    x, t = sp.symbols("x t")
    fifth = [x**5-5, x**5+625*x-25]
    cubic = [(x**3-3)*((x-1)**3-b) for b in (12,21)]
    polys = [x**4-x**3+21*x**2-11*x+121, x**4+x**3+4*x**2+13*x+169,
             x**4+2*x**3+18*x**2+22*x+121, x**4+2*x**3+18*x**2+22*x+121]
    for f, p, expected in zip(fifth+cubic, (11,13,11,11), polys):
        coeffs = [int(c) for c in sp.Poly(f,x).all_coeffs()]
        P = finite_frobenius(coeffs, p)
        require(P.as_expr() == expected + curve_shift and P.is_irreducible, "frobenius")
        ratio = sp.resultant(P.as_expr(), P.as_expr().subs(x,t*x), x)
        rest, remainder = sp.div(sp.Poly(ratio,t), sp.Poly((t-1)**4,t))
        require(remainder.is_zero and rest.degree() == 12 and rest.eval(1) != 0, "simplicity")
        require(all(not fac.is_cyclotomic for fac, multiplicity in rest.factor_list()[1]), "simplicity")
    second_at_11 = finite_frobenius([1,0,0,0,625,-25],11)
    require(sp.expand((x*x-4*x+11)*(x*x+3*x+11)) == second_at_11.as_expr(), "distinct")
    p12, p21 = [finite_frobenius([int(c) for c in sp.Poly(f,x).all_coeffs()],13).as_expr()
                for f in cubic]
    cross = sp.Poly(sp.resultant(p12,p21.subs(x,t*x),x),t)
    require(cross.degree() == 16 and all(not fac.is_cyclotomic for fac,k in cross.factor_list()[1]), "distinct")


def check_fifth(anchor_loss=4):
    X, th = sp.symbols("X th")
    F = sp.expand(((1+th*X)**5-1)/th**5)
    require(F.coeff(X) == 5/th**4 and F.coeff(X,5) == 1, "fifth-chart")
    require(sp.expand(sp.cyclotomic_poly(5,th+1)) == th**4+5*th**3+10*th**2+10*th+5, "fifth-chart")
    for j, h_power, h_scale in [(1,2,0),(2,4,-1)]:
        root, theta = Q(j,5), Q(1,4)
        c = root + theta
        ordinate = (j+5*theta)/2
        s = 2*ordinate - 3*c
        require(s == 2*root + 2*theta and (4*j+5) % 2 == 1, "fifth-chart")
        if j == 2:
            require(4+root > 2*ordinate and 4 > 1+4*root, "fifth-chart")
        w = Q(j+1,5)
        require(h_power*root+h_scale == w and w < c, "fifth-divisor")
        # Terms of (beta+r)^5-a: the independent initial term is r^5.
        other = [1+(5-k)*root+k*w for k in range(1,5)]
        require(min(other) > 5*w and 5*w == j+1, "fifth-divisor")
        require(len({(i*root)%1 for i in range(5)}) == 5, "fifth-divisor")
        lower = j+1-root-2*w
        require(lower-s == Q(1,10), "fifth-divisor")
    # All breakpoints and tail slopes of min((1/4-lambda)_+,4lambda)-2d lambda.
    tie = Q(1,4)/(1+anchor_loss)
    def excess(lam,d):
        return min(max(0,Q(1,4)-lam),anchor_loss*lam)-2*d*lam
    require(tie == Q(1,20) and max(excess(x,1) for x in (0,tie,Q(1,4))) == Q(1,10), "fifth-upper")
    require(max(excess(x,2) for x in (0,tie,Q(1,4))) == 0, "fifth-upper")


def check_ternary(t=Q(33,40), basis_step=7):
    h, X = sp.symbols("h X")
    require(sp.expand(sp.cyclotomic_poly(3,h+1)) == h**2+3*h+3, "ternary-chart")
    require(sp.expand(((1+h*X)**3-1)/h**3) == X**3+3*X**2/h+3*X/h**2, "ternary-chart")
    for b,k in ((12,1),(21,-1)):
        require((b//3-1) % 3 == 0 and b//3 % 9 != 1, "ternary-wild")
        require((1+3*k**3-b//3) % 9 == 0, "ternary-key")
        require(Q(1,3)+Q(4,3)/3 == Q(7,9), "ternary-key")
    require({(3*i+basis_step*j) % 9 for i in range(3) for j in range(3)} == set(range(9)), "ternary-basis")
    require(math.gcd(40,9) == 1 and Q(7,9)<t<Q(5,6), "ternary-depth")
    require(3*t-Q(22,9)>0 and 3*t-2>0, "ternary-depth")
    require(2*(Q(5,3)-3*t/2)+4*t/2-Q(5,2) == Q(1,120), "ternary-depth")
    c = Q(5,6)
    # Symmetric same-tube bound has its minimum at a corner.
    require(min(c-abs(x-y)/2 for x in (0,c) for y in (0,c)) == Q(5,12), "ternary-upper")
    require(max(min(2*v,Q(2,3))-3*v/2-Q(5,12) for v in (0,Q(1,3),2*c)) <= 0, "ternary-upper")
    require(2*Q(5,12)>Q(2,3) and 4*Q(1,2)==2, "ternary-upper")


def mutations(raw, blobs, source):
    controls = [
        ("archive", read_archive, (raw[:-1]+bytes([raw[-1]^1]),)),
        ("tree", check_tree, ({**blobs, "BogomolovMiyaokaYau.lean": b""},)),
        ("group", check_groups, (1,)),
        ("genus", check_budgets, (3,)),
        ("additive", check_budgets, (2,2)),
        ("joint", check_joint, (Q(19,11),)),
        ("interpolation", check_descent, (1,)),
        ("retained-budget", check_descent, (2,1)),
        ("frobenius", check_examples_frobenius, (1,)),
        ("fifth-upper", check_fifth, (3,)),
        ("ternary-depth", check_ternary, (Q(4,5),)),
        ("ternary-basis", check_ternary, (Q(33,40),6)),
    ]
    for line, token in [(164,"2 / m"), (167,"m / 2"), (245,"3 * s"), (248,"1 / q"),
                        (251,"q.1.2 *"), (285,"3 * nu"), (286,"4 * g"), (287,"tau C"),
                        (288,"2 * g + 1")]:
        rows = source.splitlines()
        require(token in rows[line-1], "mutation-setup")
        rows[line-1] = rows[line-1].replace(token,"0",1)
        controls.append((f"source-{line}",source_rows,("\n".join(rows),)))
    for label, action, args in controls:
        try:
            action(*args)
        except Failure as error:
            require(str(error) == label, f"wrong rejection for {label}: {error}")
        else:
            raise Failure(f"undetected mutation: {label}")
    return len(controls)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--selftest", action="store_true")
    args = parser.parse_args()
    start = time.perf_counter()
    raw = ARCHIVE.read_bytes()
    blobs = read_archive(raw)
    source = blobs["BogomolovMiyaokaYau.lean"].decode()
    source_rows(source)
    for suite in (check_groups,check_budgets,check_joint,check_descent,
                  check_examples_frobenius,check_fifth,check_ternary):
        suite()
    print("PASS archive 346624 bytes, 41 members, four inequalities; algebra and four Jacobian certificates")
    if args.selftest:
        print(f"PASS {mutations(raw,blobs,source)} targeted mutations rejected")
    print(f"Certificate body {(time.perf_counter()-start)*1000:.3f} ms")


if __name__ == "__main__":
    main()
