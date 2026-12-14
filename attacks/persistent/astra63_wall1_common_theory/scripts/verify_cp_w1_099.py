"""Point-free lower bound and all sharp profile obstructions."""
from math import comb, gcd, log, sqrt
from fractions import Fraction as Q
from random import Random
from sympy import factorint, primerange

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


def bounds(a, b):
    assert gcd(a, b) == 1 and a >= b > 0
    B = a*b*(a+b)
    H = log(B)
    rho = log(a/b)
    factors = factorint(B)
    R = sum(log(p) for p in factors)
    depths = {p: e-4*int(p == 2) for p, e in factors.items()}
    depths = {p: E for p, E in depths.items() if E > 0}
    weights = {p: E*log(p) for p, E in depths.items()}
    W = sum(log(p)/E for p, E in depths.items())
    Y = max(weights.values(), default=0)
    Z = 1+rho+W+max((weights[p]*(1-1/E**2)
                     for p, E in depths.items()), default=0)
    return H, rho, R, depths, weights, W, Y, Z

def profile(H, weights, W, Y, Z):
    check(Z >= 1)
    check(Z >= max(W, Y)-1e-10)
    check(Z**3 >= H*log(2+H)**2/256)
    if H < 16:
        check(H*log(2+H)**2 < 256)
        return "small"
    check(sum(weights.values()) >= 3*H/4-1e-10)
    if 4*Y >= sqrt(H):
        check(log(2+H) <= 2*H**0.25)
        check(Y**3 >= H*log(2+H)**2/256)
        return "large"
    mass = sum(t for p, t in weights.items() if p >= sqrt(H))
    check(mass >= H/2-1e-10)
    check(W*Y**2 >= H*log(H)**2/8)
    check(log(H)**2*2 >= log(2+H)**2)
    return "diffuse"


counts = {"small": 0, "large": 0, "diffuse": 0}
rng = Random(990032)
for a in range(1, 161):
    for b in range(1, a+1):
        if gcd(a, b) != 1:
            continue
        H, rho, R, depths, weights, W, Y, Z = bounds(a, b)
        counts[profile(H, weights, W, Y, Z)] += 1
        check(1+rho+max(W, Y) <= Z+1e-10)
        check((R-log(2))**2 <= H*W+1e-10)
        check((R/H)**2 <= 4*Z/H)
        check(H+Z <= 4*H)
        for s in (1, 1.25, 2, 20):
            logK = max(0, log(a+b)-s*R)
            check(sqrt(H/Z) <= 3*s+sqrt(9*s*s+3*logK))
        if not depths:
            kill(R**2 <= H*W)
        if Y:
            k = max(weights, key=weights.get)
            ds = {p: E//gcd(E, rng.randint(0, E)) for p, E in depths.items()}
            q = max(weights, key=lambda p: weights[p]*(1-1/depths[p]**2))
            actual = 1+rho+weights[q]+sum(weights[p]/ds[p]**2
                                         for p in weights if p != q)
            check(actual >= Z-1e-10)
            if weights[k] > 0:
                kill(Z >= 1+rho+W+Y+1e-12)
for a, b in [(3**41, 2**31), (2**19, 1), (2**93, 1),
             (3**45, 1), (2**60, 3**14), (2**24+1, 2**12-1)]:
    if gcd(a, b) != 1:
        continue
    H, rho, R, depths, weights, W, Y, Z = bounds(a, b)
    counts[profile(H, weights, W, Y, Z)] += 1
print("primitive profiles", counts)
# Independent admissible weight lists, including the dilute branch.
ps = list(primerange(3, 30000))
extra = 0
for m in (50, 200, 700, 1000, 2000, 2700):
    for e in (1, 2, 3, 4, 7, 11, 90, 1000):
        weights = {p: e*log(p) for p in ps[:m]}
        Y = max(weights.values())
        H = sum(weights.values())+log(2)
        W = sum(log(p)/e for p in weights)
        Z = 1+W+Y*(1-1/e**2)
        extra += int(profile(H, weights, W, Y, Z) == "diffuse")
print("diffuse abstract profiles", extra)
check(extra > 0)
for p in (2, 3, 5, 7, 11, 13, 17):
    check(all(comb(p, i) % p == 0 for i in range(1, p)))
kill(set(factorint(comb(32, 5))) == set(factorint(5*27*32)))
H, rho, R, depths, weights, W, Y, Z = bounds(8, 1)
check(depths == {3: 2} and abs(W-log(3)/2) < 1e-12)
kill(depths == {2: 3, 3: 2})
# Exact constant checks, including the sharp missing-prime correction.
check(96*2048**2*16 == 3*2**31)
check(3*2**35*256 == 3*2**43)
kill(3*2**35*128 == 3*2**43)

print(f"PASS {checks} arithmetic and numerical checks, {kills} adversarial mutations killed")
