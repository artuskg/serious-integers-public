#!/usr/bin/env python3
"""Specification audit helper for packet [packet id withheld]."""

import hashlib
import math
import pathlib
import re

PACKET = [path withheld]
EXT = [path withheld]
OAI_ROOT = EXT / "openai-math/lean"
P_ROOT = EXT / "alpoge-anon-claude/projects/14-l-function-zeros/src"


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"CHECK FAILED: {msg}")


def strip_lean(s: str) -> str:
    o, i, n, d, q = [], 0, len(s), 0, False
    while i < n:
        if d:
            if s[i : i + 2] == "/-": d, i = d + 1, i + 2
            elif s[i : i + 2] == "-/": d, i = d - 1, i + 2
            else:
                if s[i] == "\n": o.append("\n")
                i += 1
        elif q:
            if s[i] == "\\" and i + 1 < n: i += 2
            else:
                if s[i] == '"': q = False
                i += 1
        elif s[i : i + 2] == "/-": d, i = 1, i + 2; o.append(" ")
        elif s[i : i + 2] == "--":
            while i < n and s[i] != "\n": i += 1
        elif s[i] == '"': q, i = True, i + 1; o.append('""')
        else: o.append(s[i]); i += 1
    return "".join(o)


def verify_packet() -> dict:
    rows = (PACKET / "SHA256SUMS").read_text(encoding="utf-8").strip().splitlines()
    check(len(rows) == 3, f"rows={len(rows)}")
    for row in rows:
        exp, fn = row.split()
        check(hashlib.sha256((PACKET / fn).read_bytes()).hexdigest() == exp, fn)

    src = (PACKET / "Frozen.lean").read_text(encoding="utf-8")
    lines = src.splitlines()
    check(lines[0].strip() == "import Mathlib", lines[0])
    direct = []
    for idx in range(1, 34):
        m = re.match(r"^import\s+([A-Za-z0-9_.]+)\s*$", lines[idx])
        check(m is not None, lines[idx])
        direct.append(m.group(1))
    landau = "OAI.NumberTheory.BirchSwinnertonDyer.BSD.P1.Location.Landau"
    check([m for m in direct if ".P1.Location." in m] == [landau], "direct Location")
    clean_f = strip_lean(src)
    for tok in ("sorry", "admit", "axiom"):
        check(re.search(rf"\b{tok}\b", clean_f) is None, f"Frozen {tok}")

    visited, queue, loc_all = set(), list(direct), set()
    imp_re = re.compile(r"(?:^|\n)\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)")
    while queue:
        mod = queue.pop()
        if mod in visited or mod == "Mathlib" or mod.startswith(("Mathlib.", "Std.", "Init.", "Lean.")):
            continue
        visited.add(mod)
        if ".P1.Location." in mod:
            loc_all.add(mod)
        fpath = (OAI_ROOT if mod.startswith("OAI.") else P_ROOT) / pathlib.Path(*mod.split(".")).with_suffix(".lean")
        check(mod.startswith(("OAI.", "P.")) and fpath.is_file(), f"missing {mod}")
        clean = strip_lean(fpath.read_text(encoding="utf-8"))
        for tok in ("sorry", "admit", "axiom"):
            check(re.search(rf"\b{tok}\b", clean) is None, f"{mod} {tok}")
        for imp in imp_re.findall(clean):
            if imp not in visited:
                queue.append(imp)
    check(loc_all == {landau}, f"transitive Location: {loc_all}")
    return {"direct": len(direct), "oai": sum(m.startswith("OAI.") for m in direct),
            "p": sum(m.startswith("P.") for m in direct), "closure": len(visited)}


def proj_ra(items: list, ops: list) -> str:
    cur = list(items)
    for op in ops:
        check(len(cur) >= 2 and op in (1, 2), "bad proj")
        if op == 1:
            return cur[0]
        cur = cur[1:]
    check(len(cur) == 1, "not leaf")
    return cur[0]


def zeta_em(s: complex) -> complex:
    N = 250
    tot = sum(n ** (-s) for n in range(1, N)) + (N ** (1 - s)) / (s - 1) + 0.5 * (N ** (-s))
    tot += (s / 12.0) * (N ** (-s - 1)) - (s * (s + 1) * (s + 2) / 720.0) * (N ** (-s - 3))
    return tot + (s * (s + 1) * (s + 2) * (s + 3) * (s + 4) / 30240.0) * (N ** (-s - 5))


def L_chi4(s: complex) -> complex:
    M = 60
    acc = sum(((-1) ** n) * ((2 * n + 1) ** (-s)) for n in range(M))
    d = [((-1) ** (M + k)) * ((2 * (M + k) + 1) ** (-s)) for k in range(30)]
    for k in range(30):
        acc += d[0] / (2 ** (k + 1))
        d = [d[i] + d[i + 1] for i in range(len(d) - 1)]
    return acc


def verify_all() -> dict:
    prim = ["FiniteLaw", "PrimeBridge", "PoleProducts", "Accounting", "Expansion", "Selection", "Sign"]
    check(proj_ra(prim, [2, 2, 2, 1]) == "Accounting", "full")
    check(proj_ra(["CalendarStep"] + prim, [2, 2, 2, 2, 1]) == "Accounting", "adapter")
    check(proj_ra(prim, [2, 2, 2, 2, 2, 2]) == "Sign", "signAdapter")

    f2_q = (2.0 - 1.0) * zeta_em(2.0 + 0j)
    check(abs(f2_q - math.pi**2 / 6.0) < 1e-12 and abs(0.0 - f2_q) > 1.6, "Q controls")
    s_half, s_z1 = 0.5 + 0j, 0.5 + 14.134725141734695j
    f_half, f_z1 = (s_half - 1.0) * zeta_em(s_half), (s_z1 - 1.0) * zeta_em(s_z1)
    check(not (0.5 < s_half.real) and abs(f_half.real - 0.73017725) < 1e-6, "boundary 1/2")
    check(not (0.5 < s_z1.real) and abs(f_z1) < 1e-10, "critical zero")

    f2_qi = (2.0 - 1.0) * zeta_em(2.0 + 0j) * L_chi4(2.0 + 0j)
    f1_qi, f075_qi = L_chi4(1.0 + 0j), (0.75 - 1.0) * zeta_em(0.75 + 0j) * L_chi4(0.75 + 0j)
    check(abs(f1_qi - math.pi / 4.0) < 1e-12 and abs(f2_qi) > 1.5 and abs(f075_qi) > 0.5, "Q(i)")

    perms = [(0, 1, 2), (1, 0, 2), (0, 2, 1), (2, 1, 0), (1, 2, 0), (2, 0, 1)]
    mul = lambda a, b: tuple(a[b[k]] for k in range(3))
    inv = lambda a: next(b for b in perms if mul(a, b) == (0, 1, 2))
    gpow = lambda a, j: (0, 1, 2) if j == 0 else mul(a, gpow(a, j - 1))
    H = {(0, 1, 2), (1, 0, 2)}
    ind = {g: sum(1.0 for x in perms if mul(inv(x), mul(g, x)) in H) / 2.0 for g in perms}
    check(ind[(0, 1, 2)] == 3.0 and ind[(1, 0, 2)] == 1.0 and ind[(1, 2, 0)] == 0.0, "S3 char")
    check(abs(sum(ind.values()) / 6.0 - 1.0) < 1e-15, "S3 m=1")

    is_p = lambda n: n >= 2 and all(n % d != 0 for d in range(2, int(math.isqrt(n)) + 1))
    fw = lambda c, p: (0.0 if (not is_p(p) or p in (2, 3)) else (
        (1.0 / 3.0 if c in ((1, 0, 2), (0, 2, 1), (2, 1, 0)) else 0.0) if p % 3 == 2 else (
            (1.0 if c == (0, 1, 2) else 0.0) if any(pow(x, 3, p) == 2 % p for x in range(1, p))
            else (0.5 if c in ((1, 2, 0), (2, 0, 1)) else 0.0))))

    ell = lambda u: math.log((1.5 + u) / (1.0 - u))
    mD = lambda u: 1.0 / (1.0 - u) - 1.0 / (1.5 + u)
    grow = lambda u, v, x: mD(u) * ell(v) * math.exp(x / 2.0)
    decay = lambda u, v, x: ell(u) * mD(v) * math.exp(-x / 2.0)

    def ovl(u: float, t1: float, v: float, t2: float, d: float) -> float:
        lo = max(t1 + math.log(1.0 - u), t2 - d + math.log(1.0 - v))
        hi = min(t1 + math.log(1.5 + u), t2 - d + math.log(1.5 + v))
        return 0.0 if hi <= lo else math.exp((t1 + t2 - d) / 2.0) * (math.exp(-lo) - math.exp(-hi))

    slots = [(0.0, 1, 0.0, (0, 1, 2)), (3.5, 64, 0.004, (1, 0, 2)), (7.2, 128, 0.002, (1, 2, 0))]
    amps = [m * math.exp(-t / 2.0) for (t, m, _, _) in slots]
    ells = [m * ell(th) for (_, m, th, _) in slots]
    mus = [m * math.exp(-t) * mD(th) for (t, m, th, _) in slots]
    dg, primes = 6.0, [p for p in range(2, int(math.exp(9.5)) + 1) if is_p(p)]

    for i in range(3):
        for j in range(3):
            dx = slots[j][0] - slots[i][0]
            check(abs(mus[i] * ells[j] - amps[i] * amps[j] * grow(slots[i][2], slots[j][2], dx)) < 1e-13, "p1")
            check(abs(ells[i] * mus[j] - amps[i] * amps[j] * decay(slots[i][2], slots[j][2], dx)) < 1e-13, "p2")

    dg_psum = 0.0
    for p in primes:
        if p not in (2, 3):
            lp = math.log(p)
            for j in range(1, int(9.5 / lp) + 1):
                pw = lp * math.exp(-(j * lp) / 2.0)
                for i1, (t1, _, u1, c1) in enumerate(slots):
                    for i2, (t2, _, u2, c2) in enumerate(slots):
                        ov = ovl(u1, t1, u2, t2, j * lp)
                        if ov > 0.0:
                            dg_psum += pw * sum(fw(g, p) for g in perms if mul(gpow(g, j), c1) == c2) * amps[i1] * amps[i2] * ov

    poles = sum((sum(mus) / dg - mus[i] / dg) * ells[i] for i in range(3))

    def J_s3(c, u: float, v: float, x: float) -> float:
        T, q = x + 2.0, 0.0
        for p in primes:
            if p <= int(math.exp(T)) and p not in (2, 3):
                lp = math.log(p)
                for j in range(1, int(T / lp) + 1):
                    o12, o21 = ovl(u, 1.0, v, 1.0 + x, j * lp), ovl(v, 1.0 + x, u, 1.0, j * lp)
                    if o12 > 0.0 or o21 > 0.0:
                        p12 = sum(fw(g, p) for g in perms if gpow(g, j) == c)
                        p21 = sum(fw(g, p) for g in perms if mul(gpow(g, j), c) == (0, 1, 2))
                        q += lp * math.exp(-(j * lp) / 2.0) * (p12 * o12 + p21 * o21)
        return q - (grow(u, v, x) + decay(u, v, x)) / dg

    bill = sum(amps[i] * amps[j] * J_s3(mul(slots[j][3], inv(slots[i][3])), slots[i][2], slots[j][2], slots[j][0] - slots[i][0])
               for i in range(3) for j in range(i + 1, 3))
    check(abs(bill - (dg_psum - poles)) < 1e-12, "Accounting S3")

    sh_nc = lambda g, p: 0.7 if (p == 41 and g == (2, 1, 0)) else (0.3 if (p == 41 and g == (0, 1, 2)) else 0.0)
    ov41 = ovl(slots[1][2], slots[1][0], slots[2][2], slots[2][0], math.log(41))
    c1, c2 = slots[1][3], slots[2][3]
    dc = sum(sh_nc(g, 41) for g in perms if mul(g, c1) == c2) * ov41
    check(ov41 > 0.0 and abs(dc - sh_nc(mul(c2, inv(c1)), 41) * ov41) < 1e-15, "right order")
    check(abs(dc - sh_nc(mul(inv(c1), c2), 41) * ov41) > 0.1, "wrong order")
    return {"f2_Q": round(f2_q.real, 6), "f_half_Q": round(f_half.real, 6), "f_z1_abs": abs(f_z1),
            "f2_Qi": round(f2_qi.real, 6), "f1_Qi": round(f1_qi.real, 6), "f075_Qi": round(f075_qi.real, 6),
            "bill_S3": round(bill, 9), "rhs_S3": round(dg_psum - poles, 9), "diff_S3": abs(bill - (dg_psum - poles))}


if __name__ == "__main__":
    print("IMPORTS:", verify_packet())
    print("INSTANCES:", verify_all())
    print("ALL CHECKS PASSED")
