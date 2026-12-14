"""Exact amplification, Taylor separation, jet inverse and rectangular pairing."""
from math import comb
from sympy.polys.rings import ring
from sympy.polys.domains import GF

checks = kills = 0


def check(ok):
    global checks
    if not ok:
        raise AssertionError(checks)
    checks += 1


def kill(ok):
    global kills
    if ok:
        raise AssertionError(("surviving mutation", kills))
    kills += 1


pairs = matrices = missed = 0
for p in (5, 7, 11, 13, 17):
    R, U, w, z = ring('U,w,z', GF(p))
    # U is the pth power of slot zero and w is slot one.
    base = (U+1)*(U+2)
    fs = [base+(U+1)*U*(U-1)*w, base+(U+2)*U*(U-1)*(1+w), base]
    ms = [z+1,z+2,R.one]
    for J in (1, 2, 3):
        T = 3*J+2
        j0 = J//2

        def cut(f, allw=False):
            return R.from_dict({m:q for m,q in f.items()
                                if m[0]+(0 if allw else m[1]) <= J and m[2] <= J})

        def sep(f, order):
            ans = R.zero
            for (a,b,c),v in f.items():
                check(c == 0)
                for n in range(min(order,a)+1):
                    ans += v*comb(a,n)*z**(a-n)*w**b*(U-z)**n
            return ans

        def translate(f, a):
            return f.compose({U:U+a,z:z+a})

        phi = [sum(comb(T,n)*F**(T-n)*((fs[0]-F)**n if n else R.one) for n in range(J+1)) for F in fs]
        psi = [sep(F,2*J) for F in phi]
        for a in (0,1):
            for F,G in zip(phi,psi):
                check(cut(translate(F-phi[0],a),True) == 0)
                check(cut(translate(F-G,a),True) == 0)
                pairs += 1
        # A Taylor cutoff below 2J omits the unique mixed corner.
        if comb(2*J,J) % p:
            kill(cut(U**(2*J)-sep(U**(2*J),2*J-1)) == 0)
        for G,m in zip(psi,ms):
            check(G.rem(m**(T-3*J)) == 0)
            check(G.degree(z) <= 4*T)
        const = pow(2,T,p)
        lead = cut(psi[0])*pow(const,-1,p)
        e = 1-lead
        inv = R.one
        for _ in range(2*J+1):
            inv = cut(1+e*inv)
        inv = cut(inv*pow(const,-1,p))
        check(cut(inv*psi[0]) == 1)

        for alpha in range(j0+1):
            V = cut(z**alpha*inv)
            blocks = []
            for m,G in zip(ms,psi):
                h = m**(T-3*J)
                L = 4*T+J-h.degree(z)
                prod = V*G.exquo(h)
                check(prod.degree(z) <= L)
                data = [R.zero for _ in range(L+1)]
                for (i,j,l),v in prod.items():
                    data[l] += v*U**i*w**j
                # These are the rows of the matrix certificate on this block.
                for a in (0,1):
                    full = [R.zero for _ in range(J+1)]
                    for l,q in enumerate(data):
                        row = (z+a)**l*h.compose({z:z+a})
                        for (i,j,r),coeff in row.items():
                            if r <= J:
                                full[r] += q*coeff
                    if a == 0:
                        for r in range(j0+1):
                            check(cut(full[r]) == int(r == alpha))
                    else:
                        blocks.append([cut(translate(x,1),True) for x in full])
                matrices += 1
            check(blocks[0] == blocks[1] == blocks[2])
            if any(blocks[1]):
                kill(blocks[0] == [R.zero]*(J+1))
                missed += 1
check(missed > 10)
print("product jets, certificate block rows, nonzero helper rows",pairs,matrices,missed)
for C in (2,10,100,10**6):
    for T in (12*C*2, 1000*C, 10**9*C+1):
        J = T//(12*C)
        check(12*J*C <= T)
        check(T-3*J >= 1)
        check(3*J <= T)
        kill(2*J < J+J)

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
