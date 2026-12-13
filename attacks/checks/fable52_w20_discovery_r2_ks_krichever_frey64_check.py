#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""Standalone verifier for the Wave 20 discovery seat 1, round 2.

Report: attacks/wave-20/fable52_w20_discovery_r2_ks_krichever_frey64.md

What is checked (identifiers are the ones quoted in the report):

  A  tower and modular origin of the degree-64 pencil, the two cubics and the
     degree-8 companion (polynomial identities, q-expansions, special values)
  B  the X_1(6) placement E_{A,B}: model, fibres, prime starts 3..43, and the
     four placements at the starts 3..13
  C  exhaustive Belyi searches S1, S3 (default), S5 (--full) and the free-cusp
     solver with its controls; sample chunks of the nine-cusp search
  D  exact arithmetic: thresholds, the mixture linear programme, the cone
     lemma index tables, permutation certificates, archive exponents
  E  level 37: saturated lattice, sextic criterion, perturbations
  F  level 110: pivot ledger, Noether rank, decoys, integral Noether index,
     congruence numbers, rigidity input
  G  levels 330 and 1218 (--full)
  I  Front 1: isotriviality, the moving family, the S1b chain, local characters

Every adversarial mutation (identifier MUT.*) changes one input of a check and
must be rejected by the same predicate that accepts the true input.

Requirements: Python >= 3.8 (standard library only) and PARI/GP >= 2.13 as `gp`
on PATH.  The script writes no files.  Exit status 0 iff every check passes and
every mutation is rejected.

  python3 -B <this file>                 default suite
  python3 -B <this file> --full          adds S5, levels 330 and 1218, a slow chunk
  python3 -B <this file> --nine-all      complete nine-cusp search (152577 cases)
                         [--jobs J]      J parallel gp processes (default 4)
  python3 -B <this file> --only A,D      run selected sections
"""
import argparse
import itertools
import math
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as Fr

CHECKS = []      # (identifier, ok, detail)
MUTATIONS = []   # (identifier, rejected, detail)


def check(cid, ok, detail=""):
    CHECKS.append((cid, bool(ok), str(detail)))
    print("  [%s] %s %s" % ("ok" if ok else "FAIL", cid, ("- " + str(detail)) if detail and not ok else ""))


def mutation(mid, rejected, detail=""):
    MUTATIONS.append((mid, bool(rejected), str(detail)))
    print("  [%s] %s %s" % ("rejected" if rejected else "NOT REJECTED", mid, ("- " + str(detail)) if detail and not rejected else ""))


def run_gp(script, timeout=7200):
    """Run a GP script; return the dictionary of '@@key=value' lines."""
    proc = subprocess.run(["gp", "-q", "-f"], input=script, capture_output=True, text=True, timeout=timeout)
    out = {}
    for line in proc.stdout.splitlines():
        if line.startswith("@@"):
            key, _, val = line[2:].partition("=")
            out[key.strip()] = val.strip()
    out["__rc__"] = str(proc.returncode)
    if "@@" not in proc.stdout:
        out["__err__"] = (proc.stderr or proc.stdout)[-600:]
    return out


def expect(res, key, want, cid=None):
    got = res.get(key)
    check(cid or key, got == want, "got %r, want %r%s" % (got, want, (" | " + res.get("__err__", "")) if got is None else ""))


def reject(res, key, accept_value, mid=None):
    """A mutation is rejected when its predicate does not return the accepting value."""
    got = res.get(key)
    mutation(mid or key, got is not None and got != accept_value, "got %r" % (got,))


# ---------------------------------------------------------------------------
# GP library: triangular Belyi solver for the target orbifold (2,3,oo).
#   J = E3*P^3/(kappa*M),  J - 1728 = E2*Q^2/(kappa*M),  M = prod ms[i]^ns[i],
#   width b at infinity.  With R = rad(M), L = R*M'/M:
#     Q = [R(E3'P + 3 E3 P') - E3 P L]/b,   R(E2'Q + 2 E2 Q') - E2 Q L = b P^2.
#   The coefficient of the unknown p_k at step k is -(b+6k)(b-k)/b, so all
#   coefficients of P are determined successively except one free parameter
#   at k = b; the remaining equations give a univariate gcd.
# ---------------------------------------------------------------------------
GP_TRI = r"""
default(parisizemax, 6*10^9);
z = 'z; par = 'par; e = 'e;
belyitri(ms, ns, b, E2, E3) =
{
  my(R, L, mu, dP, dQ, P, Q, Eq, c, lin, g, cs, resid);
  R = prod(i=1, #ms, ms[i]);
  L = sum(i=1, #ms, ns[i]*deriv(ms[i], z)*(R\ms[i]));
  mu = sum(i=1, #ms, ns[i]*poldegree(ms[i], z)) + b;
  if((mu - poldegree(E3, z)) % 3 || (mu - poldegree(E2, z)) % 2, return([-1, 0]));
  dP = (mu - poldegree(E3, z))/3; dQ = (mu - poldegree(E2, z))/2;
  P = z^dP; resid = 0;
  for(k = 1, dP,
    Q = (R*(deriv(E3, z)*P + 3*E3*deriv(P, z)) - E3*P*L)/b;
    Eq = R*(deriv(E2, z)*Q + 2*E2*deriv(Q, z)) - E2*Q*L - b*P^2;
    c = polcoef(Eq, 2*dP - k, z);
    if(k == b, resid = c; P += par*z^(dP - k); next);
    lin = -(b + 6*k)*(b - k)/b;
    P += (-c/lin)*z^(dP - k));
  Q = (R*(deriv(E3, z)*P + 3*E3*deriv(P, z)) - E3*P*L)/b;
  Eq = R*(deriv(E2, z)*Q + 2*E2*deriv(Q, z)) - E2*Q*L - b*P^2;
  if(resid != 0, return([0, ["resonance", resid]]));
  cs = vector(2*dP, i, polcoef(Eq, i - 1, z));
  if(b > dP,
    if(cs == vector(2*dP), return([1, [0, P, Q]]), return([0, ["rigid", 0]])));
  g = 0; for(i = 1, #cs, g = gcd(g, cs[i]));
  if(g == 0, return([1, ["free", P, Q]]));
  if(poldegree(g, par) <= 0, return([0, ["gcd1", 0]]));
  return([1, [g/pollead(g, par), P, Q]]);
}
\\ genuine: at a root of the factor, P is coprime to rad(M)*E2*E3 and E3*P^3 - E2*Q^2 = k*M with k != 0
classify(ms, ns, E2, E3, res) =
{
  my(g = res[1], P = res[2], Q = res[3], R, M, fa, ng = 0, nd = 0, L = List(), f, Pm, Qm, rr, D, k);
  R = prod(i = 1, #ms, ms[i]); M = prod(i = 1, #ms, ms[i]^ns[i]);
  if(g === "free", return([-1, -1, ["free"]]));
  if(g === 0,
    rr = polresultant(P, R*E2*E3, z); D = E3*P^3 - E2*Q^2;
    k = if(poldegree(D, z) == poldegree(M, z), pollead(D, z), 0);
    if(rr != 0 && k != 0 && D == k*M, return([1, 0, [0]]), return([0, 1, []])));
  fa = factor(g);
  for(i = 1, matsize(fa)[1],
    f = fa[i, 1];
    Pm = P*Mod(1, f); Qm = Q*Mod(1, f);
    rr = polresultant(Pm, R*E2*E3, z);
    D = E3*Pm^3 - E2*Qm^2;
    k = polcoef(D, poldegree(M, z), z);
    if(rr != 0 && k != 0 && D == k*M, ng++; listput(L, f), nd++));
  return([ng, nd, Vec(L)]);
}
tally = vector(6);  \\ parity, resonance, rigid, gcd1, degenerate only, genuine
run1(ms, ns, b, E2, E3) =
{
  my(r, cl);
  r = belyitri(ms, ns, b, E2, E3);
  if(r[1] == -1, tally[1]++; return(0));
  if(r[1] == 0, if(r[2][1] == "resonance", tally[2]++, if(r[2][1] == "rigid", tally[3]++, tally[4]++)); return(0));
  cl = classify(ms, ns, E2, E3, r[2]);
  if(cl[1] <= 0, tally[5]++; return(0));
  tally[6]++; return(1);
}
"""

# Free-cusp extension: one unknown rational cusp e; elimination of the free
# parameter by resultants, rational roots in e, re-test with the solver above.
GP_FREE = r"""
eqs2(ms, ns, b) =
{
  my(R, L, mu, dP, P, Q, Eq, c, lin, resid = 0);
  R = prod(i = 1, #ms, ms[i]);
  L = sum(i = 1, #ms, ns[i]*deriv(ms[i], z)*(R\ms[i]));
  mu = sum(i = 1, #ms, ns[i]*poldegree(ms[i], z)) + b;
  if(mu % 6, error("index not divisible by 6"));
  dP = mu/3;
  P = z^dP;
  for(k = 1, dP,
    Q = (R*3*deriv(P, z) - P*L)/b;
    Eq = R*2*deriv(Q, z) - Q*L - b*P^2;
    c = polcoef(Eq, 2*dP - k, z);
    if(k == b, resid = c; P += par*z^(dP - k); next);
    lin = -(b + 6*k)*(b - k)/b;
    P += (-c/lin)*z^(dP - k));
  Q = (R*3*deriv(P, z) - P*L)/b;
  Eq = R*2*deriv(Q, z) - Q*L - b*P^2;
  if(resid != 0, error("resonance residual nonzero"));
  [vector(dP, i, polcoef(Eq, i - 1, z)), dP];
}
ratroots(G) =
{ my(fa, L = List());
  if(G == 0 || poldegree(G, e) <= 0, return([]));
  if(poldegree(G, par) > 0, error("eliminant still depends on par"));
  fa = factor(G);
  for(i = 1, matsize(fa)[1], if(poldegree(fa[i, 1], e) == 1, listput(L, -polcoef(fa[i, 1], 0, e)/polcoef(fa[i, 1], 1, e))));
  Vec(L);
}
\\ [status, info]: 0 none (info = rational candidates examined), 1 genuine (info = [e0, factors] list), 2 flagged
case2g(ms, ns, b, excl) =
{
  my(r, cs, dP, G, g2 = 1, ge = 1, nz, cand, out = List(), ord, i1);
  r = eqs2(ms, ns, b); cs = r[1]; dP = r[2];
  nz = select(x -> x != 0, cs);
  if(#nz == 0, return([2, "all equations vanish"]));
  if(b > dP,
    G = 0; for(i = 1, #nz, G = gcd(G, nz[i]); if(poldegree(G, e) <= 0, break));
  ,
    g2 = 0; for(i = 1, #nz, g2 = gcd(g2, nz[i]); if(poldegree(g2, par) <= 0 && poldegree(g2, e) <= 0, break));
    if(poldegree(g2, par) > 0 || poldegree(g2, e) > 0,
      nz = apply(x -> x\g2, nz);
      ge = content(g2, par); if(type(ge) != "t_POL", ge = 1));
    ord = vecsort(vector(#nz, i, [poldegree(nz[i], par), i]));
    i1 = ord[1][2];
    if(poldegree(nz[i1], par) <= 0,
      G = nz[i1];
    ,
      G = 0;
      for(k = 2, #ord, G = gcd(G, polresultant(nz[i1], nz[ord[k][2]], par)); if(G != 0 && poldegree(G, e) <= 0, break)));
    if(G == 0, return([2, "resultants vanish"])));
  cand = Set(concat(ratroots(G), ratroots(ge)));
  for(i = 1, #cand, my(e0 = cand[i], ms0, rr, cl);
    if(setsearch(Set(excl), e0), next);
    ms0 = subst(ms, e, e0);
    rr = belyitri(ms0, ns, b, 1, 1);
    if(rr[1] == 1, cl = classify(ms0, ns, 1, 1, rr[2]); if(cl[1] > 0, listput(out, [e0, cl[3]]))));
  if(#out, return([1, Vec(out)]));
  [0, #cand];
}
\\ fm: finite rational marks; Gp: irreducible cusp polynomial; top: oo or an element of fm (placed at infinity);
\\ wd: widths at fm; winf, wg, we: widths at infinity, at the roots of Gp, at the free cusp.
conf(fm, Gp, top, wd, winf, wg, we) =
{
  my(ms = List(), ns = List(), ex = List(), b = 0, Gt);
  if(type(top) == "t_INFINITY",
    return([concat(concat(vector(#fm, i, z - fm[i]), [Gp/pollead(Gp, z)]), [z - e]), concat(concat(wd, [wg]), [we]), winf, fm]));
  for(i = 1, #fm,
    if(fm[i] == top, b = wd[i], listput(ms, z - 1/(fm[i] - top)); listput(ns, wd[i]); listput(ex, 1/(fm[i] - top))));
  if(b == 0, error("top is not a mark"));
  listput(ms, z); listput(ns, winf); listput(ex, 0);
  Gt = numerator(subst(Gp, z, top + 1/z)); Gt = Gt/pollead(Gt, z);
  listput(ms, Gt); listput(ns, wg);
  listput(ms, z - e); listput(ns, we);
  [Vec(ms), Vec(ns), b, Vec(ex)];
}
gsearch(fm, Gp, top, wd, winf, wg, we) =
{ my(cf = conf(fm, Gp, top, wd, winf, wg, we), r);
  r = case2g(cf[1], cf[2], cf[3], cf[4]);
  if(r[1] == 1 && type(top) != "t_INFINITY", r[2] = apply(x -> [top + 1/x[1], x[2]], r[2]));
  r;
}
Gw0 = 16*z^2*(z-1)^2 + 136*z*(z-1) + 1;
\\ nine cusps on the w-line: 0, 1, 1/2, oo, the four roots of Gw0 and one free rational cusp; index 42
nine(n0, c, f, b, g, ne) =
{ my(mx = vecmax([n0, c, f, b]), top);
  top = if(b == mx, oo, n0 == mx, 0, c == mx, 1, 1/2);
  gsearch([0, 1, 1/2], Gw0, top, [n0, c, f], b, g, ne);
}
ninechunk(gw, ne) =
{ my(S4 = 42 - 4*gw - ne, n = 0, found = 0, flagged = 0, cands = 0, r, bw);
  for(n0 = 1, S4 - 3, for(cw = 1, S4 - n0 - 2, for(fw = 1, S4 - n0 - cw - 1,
    bw = S4 - n0 - cw - fw; n++;
    r = iferr(nine(n0, cw, fw, bw, gw, ne), E, [2, Str(E)]);
    if(r[1] == 0, cands += r[2]);
    if(r[1] == 1, found++);
    if(r[1] == 2, flagged++))));
  [n, found, flagged, cands];
}
"""


# ---------------------------------------------------------------------------
# Section A: tower, modular origin, special values, q-expansions
# ---------------------------------------------------------------------------
GP_A = r"""
default(parisizemax, 2*10^9);
A = 'A; B = 'B; p = 'p; q = 'q; l = 'l; u = 'u; h = 'h; y = 'y; x = 'x;
pen(c) = (A*(A+8*B)^3 - c*B*(A-B)^3 == (A^2-20*A*B-8*B^2)^2);
cub1(c) = ((A-B)^2*(A+8*B) + c*A*B^2 == (A+2*B)^3);
cub2(c) = ((A-B)*(A+8*B)^2 - c*A^2*B == (A-4*B)^3);
print("@@A.pencil=", pen(64)); print("@@MUT.A.pencil63=", pen(63));
print("@@A.cubic1=", cub1(27)); print("@@A.cubic2=", cub2(27)); print("@@MUT.A.cubic26=", cub1(26));
\\ the pencil is the X_0(3) j-map, the two cubics are the two X_0(2) j-maps
x3(a, b) = (subst(subst(A*(A+8*B)^3/(64*B*(A-B)^3), A, h + a), B, b)*1728 == (h+27)*(h+243)^3/h^3);
print("@@A.pencil_is_X0_3=", x3(27, 27)); print("@@MUT.A.X0_3_shift=", x3(27, 26));
print("@@A.cubic1_is_X0_2=", subst(subst((A+2*B)^3/(27*A*B^2), A, h), B, 8)*1728 == (h+16)^3/h);
print("@@A.cubic2_is_X0_2=", subst(subst((A-4*B)^3/(-27*A^2*B), A, h), B, -64)*1728 == (h+256)^3/h^2);
\\ the two branches at t = p^4
t = p^4; Cc = t - 1;
br(j) = if(j, [t-2, 16*t^2*Cc, t^2+4*Cc], [2*t-1, -16*t*Cc, 1-4*t*Cc]);
tow(g1) = { my(v = br(0), F = v[1], Bv = v[2], D = v[3], Av = -F^4, qq = 4*t*(t-1));
  [Av - Bv == -D^2, F^2 == qq+1, D == 1-qq, Av == -(qq+1)^2, Bv == -4*qq, -(Av+8*Bv) == qq^2+g1*qq+1, Av/Bv == (qq+1)^2/(4*qq)] };
towm() = { my(v = br(1), F = v[1], Bv = v[2], D = v[3], Av = -F^4, w = br(0));
  [Av - Bv == -D^2, Av == p^16*subst(-w[1]^4, p, 1/p), Bv == p^16*subst(w[2], p, 1/p), D == p^8*subst(w[3], p, 1/p)] };
print("@@A.tower_plus=", tow(34)); print("@@A.tower_minus=", towm()); print("@@MUT.A.G33=", tow(33));
print("@@A.companion=", [1 + 4*t*Cc == (2*t-1)^2, (t-2)^2 + 4*Cc == t^2]);
wr(j, c) = { my(v = br(j), F = v[1], Bv = v[2], D = v[3], Av = -F^4); deriv(Av, p)*Bv - Av*deriv(Bv, p) == c*p^(3+4*j)*F^3*D };
print("@@A.wronskian=", [wr(0, -64), wr(1, -64)]); print("@@MUT.A.wronskian_sign=", [wr(0, 64), wr(1, 64)]);
\\ irreducibility of the marks over Q
{ my(v0 = br(0), v1 = br(1), G0 = -(-v0[1]^4 + 8*v0[2]), G1 = -(-v1[1]^4 + 8*v1[2]));
  print("@@A.irreducible=", [polisirreducible(G0), polisirreducible(G1), polisirreducible(v0[3]), polisirreducible(v1[3]), polisirreducible(v0[1]), polisirreducible(v1[1])]);
  print("@@A.Cfactors=", factor(Cc)[, 1]~);
  print("@@A.degrees=", [poldegree(G0), poldegree(v0[3]), poldegree(v0[1]), poldegree(Cc)]);
  \\ ramification of p -> z = A/B (plus branch): 4^4 over 0, 2^8 over 1, (4,1^4,8) over oo
  print("@@A.zmap=", [poldegree(v0[1]^4), factor(v0[2])[, 2]~, poldegree(v0[1]^4) - poldegree(v0[2])]) }
\\ X(2) -> X_0(2) -> X_0(2)^+
jl = 256*(l^2-l+1)^3/(l^2*(l-1)^2);
ju(uu) = 64*(4-uu)^3/uu^2;
print("@@A.j_lambda_u=", jl == ju(4*l*(1-l)));
print("@@A.j_u_h=", ju(-64/h) == (h+16)^3/h);
print("@@A.elliptic_u=", ju(u) - 1728 == -64*(u-1)*(u+8)^2/u^2);
jres(z0) = { my(r = polresultant((q+1)^2 - 4*z0*q, y*q^2 - 64*(4+q)^3, q)); r/pollead(r, y) };
print("@@A.j_at_z0=", jres(0) == (y-1728)^2);
print("@@A.j_at_z1=", jres(1) == (y-8000)^2);
print("@@A.j_at_zm8=", jres(-8) == y^2 - 4621696*y - 6902411264);
print("@@MUT.A.j_at_z2=", jres(2) == (y-8000)^2);
print("@@A.j_zm8_disc=", core(poldisc(y^2 - 4621696*y - 6902411264)));
\\ z = -8 is not a CM point: the quadratic is the class polynomial of no discriminant of class number two
\\ (there are 29 of them, the largest being -427); control: the same comparison finds the CM value of discriminant -24
{ my(f = y^2 - 4621696*y - 6902411264, f24 = polclass(-24, 0, y), n2 = 0, hit = 0, ctl = 0);
  for(d = 3, 2000, if((-d) % 4 > 1, next);
    if(qfbclassno(-d) == 2, n2++; my(hc = polclass(-d, 0, y)); if(hc == f, hit++); if(hc == f24, ctl++)));
  print("@@A.j_zm8_not_cm=", [n2, hit]); print("@@MUT.A.cm_control=", ctl) }
\\ the 9-configuration
orb(v) = Set([v, 1/v, 1-v, 1/(1-v), v/(v-1), (v-1)/v]);
cr(a, b, c) = (c-a)/(c-b);
print("@@A.crossratio=", [orb(cr(0, 1, -8)), orb(cr(0, -8, -9)), orb(cr(0, -64, 512)), orb(cr(0, -27, -243))]);
print("@@MUT.A.crossratio7=", orb(cr(0, 1, -7)) == orb(cr(0, -8, -9)));
print("@@A.special_X0_2=", (h+256)^3 - 1728*h^2 == (h-512)^2*(h+64));
print("@@A.special_X0_3=", (h+27)*(h+243)^3 - 1728*h^3 == (h^2-486*h-19683)^2);
\\ q-expansions
default(seriesprecision, 80);
Eq(n) = eta(q^n + O(q^81));
jq = ellj(q + O(q^80));
J6(tt) = (tt+6)^3*(tt^3+18*tt^2+84*tt+24)^3/(tt*(tt+8)^3*(tt+9)^2);
T6(k) = q*Eq(2)*Eq(6)^k/(Eq(1)^5*Eq(3));
print("@@A.q_X0_6=", valuation(J6(72*T6(5)) - jq, q) >= 70);
print("@@MUT.A.q_X0_6_eta=", valuation(J6(72*T6(4)) - jq, q) >= 70);
h2 = 4096*q*Eq(2)^24/Eq(1)^24;
print("@@A.q_X0_2=", valuation((h2+16)^3/h2 - jq, q) >= 70);
print("@@A.q_fricke=", valuation((4096/h2+16)^3/(4096/h2) - subst(truncate(jq + O(q^39)), q, q^2), q) >= 70);
h3 = Eq(1)^12/(q*Eq(3)^12);
print("@@A.q_X0_3=", valuation((h3+27)*(h3+243)^3/h3^3 - jq, q) >= 70);
{ my(tt = 't, num = (tt+6)^3*(tt^3+18*tt^2+84*tt+24)^3 - 1728*tt*(tt+8)^3*(tt+9)^2);
  print("@@A.X0_6_torsionfree=", num == (tt^2+12*tt+24)^2*(tt^4+24*tt^3+192*tt^2+504*tt-72)^2) }
"""


def section_A():
    print("Section A: tower and modular origin")
    r = run_gp(GP_A)
    for key in ("A.pencil", "A.cubic1", "A.cubic2", "A.pencil_is_X0_3", "A.cubic1_is_X0_2", "A.cubic2_is_X0_2",
                "A.j_lambda_u", "A.j_u_h", "A.elliptic_u", "A.j_at_z0", "A.j_at_z1", "A.j_at_zm8",
                "A.special_X0_2", "A.special_X0_3", "A.q_X0_6", "A.q_X0_2", "A.q_fricke", "A.q_X0_3",
                "A.X0_6_torsionfree"):
        expect(r, key, "1")
    expect(r, "A.tower_plus", "[1, 1, 1, 1, 1, 1, 1]")
    expect(r, "A.tower_minus", "[1, 1, 1, 1]")
    expect(r, "A.companion", "[1, 1]")
    expect(r, "A.wronskian", "[1, 1]")
    expect(r, "A.irreducible", "[1, 1, 1, 1, 1, 1]")
    expect(r, "A.Cfactors", "[p - 1, p + 1, p^2 + 1]")
    expect(r, "A.degrees", "[16, 8, 4, 4]")
    expect(r, "A.zmap", "[16, [1, 4, 1, 1], 8]")
    expect(r, "A.j_zm8_disc", "2")
    expect(r, "A.j_zm8_not_cm", "[29, 0]")
    orbit = "[-8, 9, -1/8, 1/9, 8/9, 9/8]"
    expect(r, "A.crossratio", "[%s, %s, %s, %s]" % (orbit, orbit, orbit, orbit))
    reject(r, "MUT.A.pencil63", "1")
    reject(r, "MUT.A.cubic26", "1")
    reject(r, "MUT.A.X0_3_shift", "1")
    reject(r, "MUT.A.G33", "[1, 1, 1, 1, 1, 1, 1]")
    reject(r, "MUT.A.wronskian_sign", "[1, 1]")
    reject(r, "MUT.A.j_at_z2", "1")
    reject(r, "MUT.A.cm_control", "0")
    reject(r, "MUT.A.crossratio7", "1")
    reject(r, "MUT.A.q_X0_6_eta", "1")


# ---------------------------------------------------------------------------
# Section B: the X_1(6) placement E_{A,B}
# ---------------------------------------------------------------------------
GP_B = r"""
default(parisizemax, 4*10^9);
A = 'A; B = 'B; p = 'p; c = 'c;
J6(tt) = (tt+6)^3*(tt^3+18*tt^2+84*tt+24)^3/(tt*(tt+8)^3*(tt+9)^2);
{ my(e = ellinit([1-c, -(c+c^2), -(c+c^2), 0, 0]));
  print("@@B.tate_disc=", e.disc == c^6*(c+1)^3*(9*c+1));
  print("@@B.tate_j=", e.j == J6(-9-1/c));
  print("@@B.tate_order6=", [ellmul(e, [0,0], 6) == [0], ellmul(e, [0,0], 3) != [0], ellmul(e, [0,0], 2) != [0]]) }
fam(k) = ellinit([A+4*B, k*A*B, A*B*(A+8*B), 0, 0]);
famchk(k) = { my(eh = fam(k));
  [eh.disc == A^6*B^3*(A-B)*(A+8*B)^2 || eh.disc == -A^6*B^3*(A-B)*(A+8*B)^2,
   eh.c4 == (A-4*B)*(A^3+12*A^2*B+48*A*B^2-64*B^3),
   eh.c6 == (A^2+4*A*B-8*B^2)*(A^4+8*A^3*B+512*A*B^3-512*B^4) || eh.c6 == -(A^2+4*A*B-8*B^2)*(A^4+8*A^3*B+512*A*B^3-512*B^4),
   eh.j == J6(8*(B-A)/A),
   abs(polresultant(subst(eh.c4, B, 1), subst(eh.disc, B, 1), A)) == 2^64*3^6,
   ellmul(eh, [0,0], 6) == [0] && ellmul(eh, [0,0], 3) != [0] && ellmul(eh, [0,0], 2) != [0]] };
print("@@B.family=", famchk(2)); print("@@MUT.B.family_a2=", famchk(1));
\\ fibres on the p-line
t = p^4; Cc = t - 1;
br(j) = if(j, [t-2, 16*t^2*Cc, t^2+4*Cc], [2*t-1, -16*t*Cc, 1-4*t*Cc]);
fib(j) = { my(v = br(j), F = v[1], Bv = v[2], D = v[3], Av = -F^4, G = -(Av+8*Bv), E, d, ncusp);
  E = ellinit([Av+4*Bv, 2*Av*Bv, Av*Bv*(Av+8*Bv), 0, 0]); d = E.disc;
  ncusp = vecsum(apply(f -> poldegree(f), factor(d)[, 1]~)) + 1;
  [valuation(d, p), valuation(d, Cc), valuation(d, F), valuation(d, D), valuation(d, G), 12*16 - poldegree(d),
   gcd(E.c4, d) == 1, [poldegree(E.c4), poldegree(E.c6)], max(poldegree(numerator(E.j)), poldegree(denominator(E.j))), ncusp] };
print("@@B.fibres_plus=", fib(0)); print("@@B.fibres_minus=", fib(1));
\\ prime starts
rad(n) = my(f = factor(abs(n))); prod(i = 1, matsize(f)[1], f[i,1]);
Rq(n) = abs(n)/rad(n);
{ my(ok = 0, tot = 0, okm = 0, sz = 1, disj = 1, vals = List());
  forprime(pp = 3, 43, for(j = 0, 1,
    my(tt = pp^4, C = tt-1, F = if(j, tt-2, 2*tt-1), Av = -F^4, Bv = if(j, 16*tt^2*C, -16*tt*C), D = if(j, tt^2+4*C, 1-4*tt*C), G = abs(Av+8*Bv), E, N, H, mn, rat);
    addprimes(concat([factor(C)[,1]~, factor(F)[,1]~, factor(abs(D))[,1]~, factor(G)[,1]~]));
    E = ellinit([Av+4*Bv, 2*Av*Bv, Av*Bv*(Av+8*Bv), 0, 0]);
    N = ellglobalred(E)[1]; mn = ellminimalmodel(E);
    tot++;
    if(N == rad(2*pp*C*F*D*G) && N == rad(N) && abs(mn.disc) == abs(E.disc), ok++);
    if(N == rad(2*pp*C*F*G), okm++);
    if(N*Rq(C)*Rq(F)*Rq(D)*Rq(G) != pp*C*F*abs(D)*G, disj = 0);
    H = max(abs(E.c4)^3, E.c6^2);
    rat = sqrtn(H, 6)/(2^(8*(1-j))*pp^32.);
    if(rat < 0.5 || rat > 2, sz = 0);
    if(pp == 13 && j == 0, listput(vals, Rq(F)));
    if(pp == 17 && j == 0, listput(vals, Rq(F)));
    if(pp == 19 && j == 0, listput(vals, Rq(D)));
    if(pp == 23 && j == 1, listput(vals, Rq(F)));
    if(pp == 31 && j == 1, listput(vals, Rq(D)))));
  print("@@B.starts=", [ok, tot]); print("@@MUT.B.starts_noD=", [okm, tot]);
  print("@@B.size=", sz); print("@@B.disjoint=", disj); print("@@B.repeat_quotients=", Vec(vals)) }
\\ the four placements on {0, 1, -8, oo}: the Tate curve at c_k, k = 1..4, for z -> z, -8/z, (z+8)/(z-1), 8(1-z)/(z+8)
plc(a, b) = [-a/(a+8*b), b/(a-b), -(a+8*b)/(9*a), (a-b)/(9*b)];
\\ widths at z = 0, 1, -8, oo
{ my(z = 'z, cz = plc(z, 1), wd = List());
  for(k = 1, 4, my(jk = J6(-9 - 1/cz[k]), dn = denominator(jk), nm = numerator(jk));
    listput(wd, [valuation(dn, z), valuation(dn, z-1), valuation(dn, z+8), poldegree(nm) - poldegree(dn)]));
  print("@@B.placement_widths=", Vec(wd)) }
\\ at the ten starts p <= 13: placement 1 is E_{A,B}; placement 2 has the same conductor and the same a_l (isogenous);
\\ placements 3 and 4 have conductor 3N, additive reduction I_n^* at 3 and a_l multiplied by (-3/l); torsion order 6 throughout
{ my(ok = 0, samecond = 0, tot = 0);
  forprime(pp = 3, 13, for(j = 0, 1,
    my(tt = pp^4, C = tt-1, F = if(j, tt-2, 2*tt-1), Av = -F^4, Bv = if(j, 16*tt^2*C, -16*tt*C), D = if(j, tt^2+4*C, 1-4*tt*C),
       G = abs(Av+8*Bv), cs = plc(Av, Bv), E, E0, N = vector(4), k3, same = [1, 1, 1, 1], tw = [1, 1, 1, 1]);
    addprimes(concat([factor(C)[,1]~, factor(F)[,1]~, factor(abs(D))[,1]~, factor(G)[,1]~]));
    E = vector(4, k, ellminimalmodel(ellinit([1-cs[k], -(cs[k]+cs[k]^2), -(cs[k]+cs[k]^2), 0, 0])));
    E0 = ellminimalmodel(ellinit([Av+4*Bv, 2*Av*Bv, Av*Bv*(Av+8*Bv), 0, 0]));
    for(k = 1, 4, N[k] = ellglobalred(E[k])[1]);
    k3 = vector(4, k, elllocalred(E[k], 3)[2]);
    forprime(l = 5, 600, if(N[1] % l == 0, next);
      my(a1 = ellap(E[1], l));
      for(k = 2, 4, my(ak = ellap(E[k], l));
        if(ak != a1, same[k] = 0);
        if(ak != kronecker(-3, l)*a1, tw[k] = 0)));
    tot++;
    if(E0.c4 == E[1].c4 && E0.c6 == E[1].c6 && N[2] == N[1] && N[3] == 3*N[1] && N[4] == 3*N[1]
       && vector(4, k, elltors(E[k])[1]) == [6, 6, 6, 6]
       && k3[1] > 4 && k3[2] > 4 && k3[3] < -4 && k3[4] < -4
       && same == [1, 1, 0, 0] && tw == [1, 0, 1, 1], ok++);
    if(N[2] == N[1] && N[3] == N[1] && N[4] == N[1], samecond++)));
  print("@@B.placements=", [ok, tot]); print("@@MUT.B.placements_conductor=", [samecond, tot]) }
"""


def section_B():
    print("Section B: the X_1(6) placement")
    r = run_gp(GP_B)
    expect(r, "B.tate_disc", "1")
    expect(r, "B.tate_j", "1")
    expect(r, "B.tate_order6", "[1, 1, 1]")
    expect(r, "B.family", "[1, 1, 1, 1, 1, 1]")
    # [v_p, v_C, v_F, v_D, v_G, e_infinity, multiplicative, [deg c4, deg c6], deg j, number of cusps]
    expect(r, "B.fibres_plus", "[12, 3, 24, 2, 2, 24, 1, [64, 96], 192, 34]")
    expect(r, "B.fibres_minus", "[24, 3, 24, 2, 2, 12, 1, [64, 96], 192, 34]")
    expect(r, "B.starts", "[26, 26]")
    expect(r, "B.size", "1")
    expect(r, "B.disjoint", "1")
    expect(r, "B.repeat_quotients", "[239, 49, 161, 7, 7]")
    # widths at z = 0, 1, -8, oo for the four placements: the identity and the 2-, 3-, 6-isogeny patterns
    expect(r, "B.placement_widths", "[[6, 1, 2, 3], [3, 2, 1, 6], [2, 3, 6, 1], [1, 6, 3, 2]]")
    expect(r, "B.placements", "[10, 10]")
    reject(r, "MUT.B.family_a2", "[1, 1, 1, 1, 1, 1]")
    reject(r, "MUT.B.starts_noD", "[26, 26]")
    # the claim that all four placements have the same conductor holds at no start
    reject(r, "MUT.B.placements_conductor", "[10, 10]")


# ---------------------------------------------------------------------------
# Section C: exhaustive Belyi searches
#   S1: z-line, cusps 0, -8, oo, one point of order two at z = 1, index 9 (28 width triples)
#   S3: q-line, cusps 0, -1, oo and the roots of q^2+34q+1, no elliptic points, index 18 (308)
#   S5: w-line, cusps 0, 1, 1/2, oo and the roots of G_w, index 36 (10816)   [--full]
#   nine cusps on the w-line (index 42, one free rational cusp): chunks      [sample / --nine-all]
# ---------------------------------------------------------------------------
GP_C = GP_TRI + GP_FREE + r"""
Gq = z^2 + 34*z + 1;
Gw = Gw0/16; Dw = z^2 - z - 1/4;
\\ positive controls: the X_0(6) family in three coordinates
tally = vector(6); run1([z, z+8, z-1], [6,2,1], 3, 1, 1); print("@@C.ctrl_pencil=", tally);
tally = vector(6); run1([z, z+1, z-1, Gq], [3,12,2,2], 3, 1, 1); print("@@C.ctrl_qline=", tally);
tally = vector(6); run1([z, z-1, z-1/2, Gw, Dw], [3,3,24,2,2], 6, 1, 1); print("@@C.ctrl_wline=", tally);
\\ the same predicate with one wrong width must not report a genuine solution
tally = vector(6); run1([z, z+8, z-1], [6,1,2], 3, 1, 1); print("@@MUT.C.ctrl_width=", tally);
\\ a degenerate candidate of S1 (P shares a factor with M) must be classified as non-genuine
{ my(r = belyitri([z, z+8], [1, 6], 2, z - 1, 1), cl);
  cl = if(r[1] == 1, classify([z, z+8], [1, 6], z - 1, 1, r[2]), [0, 0, []]);
  print("@@MUT.C.degenerate_as_genuine=", [r[1], cl[1] > 0]) }
\\ S1
tally = vector(6);
for(a = 1, 7, for(cc = 1, 8 - a, run1([z, z+8], [a, cc], 9 - a - cc, z - 1, 1)));
print("@@C.S1=", tally);
\\ S1 with the mark -8 moved to the true X_0(6) position -9 and no elliptic point: must find the control
tally = vector(6);
for(a = 1, 10, for(cc = 1, 11 - a, for(d = 1, 12 - a - cc - 1 + 1, my(b = 12 - a - cc - d); if(b >= 1, run1([z, z+8, z+9], [a, cc, d], b, 1, 1)))));
print("@@C.S1_positive=", tally[6] > 0);
\\ S3
{ tally = vector(6);
  for(g = 1, 7, for(a = 1, 18 - 2*g - 2, for(cc = 1, 18 - 2*g - a - 1,
    run1([z, z+1, Gq], [a, cc, g], 18 - 2*g - a - cc, 1, 1))));
  print("@@C.S3=", tally) }
{ if(FULL,
    tally = vector(6);
    for(g = 1, 8, for(a = 1, 36 - 4*g - 3, for(cc = 1, 36 - 4*g - a - 2, for(f = 1, 36 - 4*g - a - cc - 1,
      run1([z, z-1, z-1/2, Gw], [a, cc, f, g], 36 - 4*g - a - cc - f, 1, 1)))));
    print("@@C.S5=", tally)) }
\\ free-cusp solver: positive controls in three coordinates each, one negative control
{ my(r, ok = 1, tops = [oo, 0, -1]);
  for(i = 1, #tops, r = gsearch([0, -1], Gq, tops[i], [3, 12], 3, 2, 2); if(r[1] != 1 || r[2][1][1] != 1, ok = 0));
  tops = [oo, -1, 1];
  for(i = 1, #tops, r = gsearch([-1, 1], Gq, tops[i], [12, 2], 3, 2, 3); if(r[1] != 1 || r[2][1][1] != 0, ok = 0));
  print("@@C.free_controls=", ok);
  r = gsearch([0, -1], Gq, oo, [3, 11], 4, 2, 2); print("@@MUT.C.free_wrong_width=", r[1] == 1);
  r = case2g([z, z + 8, z - e], [6, 2, 1], 3, [0, -8]); print("@@C.free_pencil=", r[1] == 1 && r[2][1][1] == 1);
  r = case2g([z, z + 8, z - e], [6, 2, 3], 1, [0, -8]); print("@@C.free_pencil_b=", r[1] == 1 && r[2][1][1] == -9) }
\\ sample chunks of the nine-cusp search
print("@@C.nine_8_1=", ninechunk(8, 1));
print("@@C.nine_9_1=", ninechunk(9, 1));
if(FULL, print("@@C.nine_9_2=", ninechunk(9, 2)));
"""

# Nine-cusp search: expected [cases, genuine, flagged, rational candidates] per chunk (g, ne).
# The table is the record of the complete run; --nine-all recomputes every row.
NINE_TABLE = {
    (1, 1): [7140, 0, 0, 20], (1, 2): [6545, 0, 0, 19], (1, 3): [5984, 0, 0, 22], (1, 4): [5456, 0, 0, 20], (1, 5): [4960, 0, 0, 23],
    (1, 6): [4495, 0, 0, 24], (1, 7): [4060, 0, 0, 25], (1, 8): [3654, 0, 0, 23], (1, 9): [3276, 0, 0, 26], (1, 10): [2925, 0, 0, 23],
    (1, 11): [2600, 0, 0, 25], (1, 12): [2300, 0, 0, 22], (1, 13): [2024, 0, 0, 24], (1, 14): [1771, 0, 0, 20], (1, 15): [1540, 0, 0, 22],
    (1, 16): [1330, 0, 0, 18], (1, 17): [1140, 0, 0, 21], (1, 18): [969, 0, 0, 17], (1, 19): [816, 0, 0, 19], (1, 20): [680, 0, 0, 15],
    (1, 21): [560, 0, 0, 17], (1, 22): [455, 0, 0, 12], (1, 23): [364, 0, 0, 13], (1, 24): [286, 0, 0, 9], (1, 25): [220, 0, 0, 11],
    (1, 26): [165, 0, 0, 7], (1, 27): [120, 0, 0, 8], (1, 28): [84, 0, 0, 4], (1, 29): [56, 0, 0, 5], (1, 30): [35, 0, 0, 3], (1, 31): [20, 0, 0, 3],
    (1, 32): [10, 0, 0, 1], (1, 33): [4, 0, 0, 2], (1, 34): [1, 0, 0, 0],
    (2, 1): [4960, 0, 0, 22], (2, 2): [4495, 0, 0, 21], (2, 3): [4060, 0, 0, 24], (2, +4): [3654, 0, 0, 23], (2, 5): [3276, 0, 0, 27],
    (2, 6): [2925, 0, 0, 28], (2, 7): [2600, 0, 0, 27], (2, 8): [2300, 0, 0, 24], (2, 9): [2024, 0, 0, 26], (2, 10): [1771, 0, 0, 22],
    (2, 11): [1540, 0, 0, 23], (2, 12): [1330, 0, 0, 18], (2, 13): [1140, 0, 0, 21], (2, 14): [969, 0, 0, 17], (2, 15): [816, 0, 0, 19],
    (2, 16): [680, 0, 0, 15], (2, 17): [560, 0, 0, 17], (2, 18): [455, 0, 0, 12], (2, 19): [364, 0, 0, 13], (2, 20): [286, 0, 0, 9],
    (2, 21): [220, 0, 0, 11], (2, 22): [165, 0, 0, 7], (2, 23): [120, 0, 0, 8], (2, 24): [84, 0, 0, 4], (2, 25): [56, 0, 0, 5],
    (2, 26): [35, 0, 0, 3], (2, 27): [20, 0, 0, 3], (2, 28): [10, 0, 0, 1], (2, 29): [4, 0, 0, 2], (2, 30): [1, 0, 0, 0],
    (3, 1): [3276, 0, 0, 25], (3, 2): [2925, 0, 0, 23], (3, 3): [2600, 0, 0, 26], (3, 4): [2300, 0, 0, 24], (3, 5): [2024, 0, 0, 27],
    (3, 6): [1771, 0, 0, 28], (3, 7): [1540, 0, 0, 25], (3, 8): [1330, 0, 0, 20], (3, 9): [1140, 0, 0, 22], (3, 10): [969, 0, 0, 17],
    (3, 11): [816, 0, 0, 19], (3, 12): [680, 0, 0, 15], (3, 13): [560, 0, 0, 17], (3, 14): [455, 0, 0, 12], (3, 15): [364, 0, 0, 13],
    (3, 16): [286, 0, 0, 9], (3, 17): [220, 0, 0, 11], (3, 18): [165, 0, 0, 7], (3, 19): [120, 0, 0, 8], (3, 20): [84, 0, 0, 4],
    (3, 21): [56, 0, 0, 5], (3, 22): [35, 0, 0, 3], (3, 23): [20, 0, 0, 3], (3, 24): [10, 0, 0, 1], (3, 25): [4, 0, 0, 2], (3, 26): [1, 0, 0, 0],
    (4, 1): [2024, 0, 0, 25], (4, 2): [1771, 0, 0, 24], (4, 3): [1540, 0, 0, 26], (4, 4): [1330, 0, 0, 22], (4, 5): [1140, 0, 0, 25],
    (4, 6): [969, 0, 0, 21], (4, 7): [816, 0, 0, 22], (4, 8): [680, 0, 0, 17], (4, 9): [560, 0, 0, 17], (4, 10): [455, 0, 0, 12],
    (4, 11): [364, 0, 0, 13], (4, 12): [286, 0, 0, 9], (4, 13): [220, 0, 0, 11], (4, 14): [165, 0, 0, 7], (4, 15): [120, 0, 0, 8],
    (4, 16): [84, 0, 0, 4], (4, 17): [56, 0, 0, 5], (4, 18): [35, 0, 0, 3], (4, 19): [20, 0, 0, 3], (4, 20): [10, 0, 0, 1], (4, 21): [4, 0, 0, 2],
    (4, 22): [1, 0, 0, 0],
    (5, 1): [1140, 0, 0, 23], (5, 2): [969, 0, 0, 19], (5, 3): [816, 0, 0, 21], (5, 4): [680, 0, 0, 17], (5, 5): [560, 0, 0, 19],
    (5, 6): [455, 0, 0, 12], (5, 7): [364, 0, 0, 15], (5, 8): [286, 0, 0, 9], (5, 9): [220, 0, 0, 11], (5, 10): [165, 0, 0, 7],
    (5, 11): [120, 0, 0, 8], (5, 12): [84, 0, 0, 4], (5, 13): [56, 0, 0, 5], (5, 14): [35, 0, 0, 3], (5, 15): [20, 0, 0, 3], (5, 16): [10, 0, 0, 1],
    (5, 17): [4, 0, 0, 2], (5, 18): [1, 0, 0, 0],
    (6, 1): [560, 0, 0, 103], (6, 2): [455, 0, 0, 128], (6, 3): [364, 0, 0, 74], (6, 4): [286, 0, 0, 48], (6, 5): [220, 0, 0, 53],
    (6, 6): [165, 0, 0, 7], (6, 7): [120, 0, 0, 43], (6, 8): [84, 0, 0, 26], (6, 9): [56, 0, 0, 44], (6, 10): [35, 0, 0, 39],
    (6, 11): [20, 0, 0, 40], (6, 12): [10, 0, 0, 2], (6, 13): [4, 0, 0, 4], (6, 14): [1, 0, 0, 0],
    (7, 1): [220, 0, 0, 11], (7, 2): [165, 0, 0, 7], (7, 3): [120, 0, 0, 8], (7, 4): [84, 0, 0, 6], (7, 5): [56, 0, 0, 7], (7, 6): [35, 0, 0, 3],
    (7, 7): [20, 0, 0, 3], (7, 8): [10, 0, 0, 1], (7, 9): [4, 0, 0, 2], (7, 10): [1, 0, 0, 0],
    (8, 1): [56, 0, 0, 5], (8, 2): [35, 0, 0, 3], (8, 3): [20, 0, 0, 3], (8, 4): [10, 0, 0, 1], (8, 5): [4, 0, 0, 2], (8, 6): [1, 0, 0, 0],
    (9, 1): [4, 0, 0, 2], (9, 2): [1, 0, 0, 0],
}


def nine_cases(g, ne):
    s4 = 42 - 4 * g - ne
    return math.comb(s4 - 1, 3) if s4 >= 4 else 0


def section_C(full):
    print("Section C: Belyi searches")
    r = run_gp("FULL = %d;\n" % (1 if full else 0) + GP_C)
    expect(r, "C.ctrl_pencil", "[0, 0, 0, 0, 0, 1]")
    expect(r, "C.ctrl_qline", "[0, 0, 0, 0, 0, 1]")
    expect(r, "C.ctrl_wline", "[0, 0, 0, 0, 0, 1]")
    expect(r, "C.S1", "[0, 0, 10, 14, 4, 0]")
    expect(r, "C.S1_positive", "1")
    expect(r, "C.S3", "[0, 0, 70, 224, 14, 0]")
    if full:
        expect(r, "C.S5", "[0, 0, 1625, 9145, 46, 0]")
    expect(r, "C.free_controls", "1")
    expect(r, "C.free_pencil", "1")
    expect(r, "C.free_pencil_b", "1")
    for g, ne in ((8, 1), (9, 1)) + (((9, 2),) if full else ()):
        key = "C.nine_%d_%d" % (g, ne)
        want = NINE_TABLE.get((g, ne))
        got = r.get(key)
        ok = got is not None and want is not None and got == "[%d, %d, %d, %d]" % tuple(want)
        check(key, ok, "got %r, want %r" % (got, want))
    total = sum(nine_cases(g, ne) for g in range(1, 10) for ne in range(1, 42 - 4 * g - 4 + 1))
    check("C.nine_case_count", total == 152577 and len(NINE_TABLE) == 162, "total %d, rows %d" % (total, len(NINE_TABLE)))
    check("C.nine_table_cases", all(v[0] == nine_cases(*k) for k, v in NINE_TABLE.items()))
    check("C.nine_table_empty", all(v[1] == 0 and v[2] == 0 for v in NINE_TABLE.values()),
          "genuine or flagged rows: %r" % ([k for k, v in NINE_TABLE.items() if v[1] or v[2]],))
    mut = r.get("MUT.C.ctrl_width")
    mutation("MUT.C.ctrl_width", mut is not None and mut.endswith(", 0]"), "got %r" % (mut,))
    reject(r, "MUT.C.degenerate_as_genuine", "[1, 1]")
    reject(r, "MUT.C.free_wrong_width", "1")


def nine_all(jobs):
    print("Nine-cusp search, complete run with %d gp processes" % jobs)
    keys = sorted(NINE_TABLE)

    def one(key):
        g, ne = key
        res = run_gp(GP_TRI + GP_FREE + 'print("@@row=", ninechunk(%d, %d));\n' % (g, ne), timeout=6 * 3600)
        return key, res.get("row")

    bad = []
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        for key, got in pool.map(one, keys):
            want = "[%d, %d, %d, %d]" % tuple(NINE_TABLE[key])
            if got != want:
                bad.append((key, got, want))
            print("    chunk g=%d ne=%d: %s" % (key[0], key[1], got))
    check("C.nine_all", not bad, "mismatches: %r" % (bad[:5],))


# ---------------------------------------------------------------------------
# Section D: exact arithmetic (no computer algebra)
# ---------------------------------------------------------------------------
def threshold(margin, cost):
    """Largest eta with cost * eta/(1+eta) < margin: eta < margin/(cost - margin)."""
    return margin / (cost - margin)


def squarefree_even(limit):
    out = []
    for n in range(2, limit + 1, 2):
        m, ok, primes, d = n, True, [], 2
        while d * d <= m:
            if m % d == 0:
                m //= d
                primes.append(d)
                if m % d == 0:
                    ok = False
                    break
            d += 1
        if ok:
            if m > 1:
                primes.append(m)
            out.append((n, primes))
    return out


def plus_group_index(area_over_pi, limit=4000):
    """Indices [G0(N)+ : subgroup] for a Fuchsian group of area area_over_pi*pi, N even squarefree."""
    res = {}
    for n, primes in squarefree_even(limit):
        area_plus = Fr(1, 3)
        for pr in primes:
            area_plus *= Fr(pr + 1, 2)
        idx = Fr(area_over_pi) / area_plus
        if idx.denominator == 1:
            res[n] = int(idx)
    return res


def perm_cycles(perm):
    seen, lens = set(), []
    for i in range(len(perm)):
        if i not in seen:
            j, k = i, 0
            while j not in seen:
                seen.add(j)
                j = perm[j]
                k += 1
            lens.append(k)
    return sorted(lens)


def transitive(gens, n):
    seen, stack = {0}, [0]
    while stack:
        i = stack.pop()
        for g in gens:
            if g[i] not in seen:
                seen.add(g[i])
                stack.append(g[i])
    return len(seen) == n


def involutions(n, fixed):
    """All involutions of {0..n-1} with exactly `fixed` fixed points."""
    def rec(rest):
        if not rest:
            yield []
            return
        a = rest[0]
        for i in range(1, len(rest)):
            b = rest[i]
            for tail in rec(rest[1:i] + rest[i + 1:]):
                yield [(a, b)] + tail
    for fix in itertools.combinations(range(n), fixed):
        rest = [i for i in range(n) if i not in fix]
        if len(rest) % 2:
            continue
        for pairs in rec(rest):
            perm = list(range(n))
            for a, b in pairs:
                perm[a], perm[b] = b, a
            yield tuple(perm)


def lp_certificate(tau, n_ext, deg, weights):
    """Primal-dual certificate for the mixture programme.

    Marks are Galois orbits with degrees `deg`; the target is sum_m weights[m] x_m.  A family
    capturing the set S costs at least c_S(tau) = 1 + (n_ext[S] - 1) tau when it is extremal and
    at least 4/3 + (|S| - 4/3) tau otherwise (|S| = number of captured points).  The programme is
        minimise sum_S lambda_S c_S(tau)  subject to  sum_{S contains m} lambda_S >= weights[m].
    Returns (primal cost of the two-family mixture, dual value, dual feasible).
    """
    allm = frozenset(deg)
    pair = frozenset(m for m in deg if m != "G")
    primal = Fr(3, 4) * (1 + (n_ext[pair] - 1) * tau) + Fr(1, 4) * (1 + (n_ext[allm] - 1) * tau)
    y = {m: tau * deg[m] + (Fr(1, 4) if m != "G" else Fr(0)) for m in deg}
    dual_value = sum(weights[m] * y[m] for m in deg)
    feasible = True
    for s, n in n_ext.items():
        npts = sum(deg[m] for m in s)
        lhs = sum(y[m] for m in s)
        if lhs > 1 + (n - 1) * tau or lhs > Fr(4, 3) + (npts - Fr(4, 3)) * tau:
            feasible = False
    return primal, dual_value, feasible


def lp_exact_certificate(tau, n_min, deg, weights):
    """Exact value of the mixture programme in terms of n_min.

    n_min is the least number of affine cusps of an extremal family whose cusps contain every
    mark (24 marked points, so n_min >= 25 by the cone lemma; n_min <= 33 by the X_1(6) placement).
    Constraints used: an extremal family capturing the set S has n >= |S| affine cusps, n >= 9 when
    S is the pair C + F, and n >= n_min when S is everything; any other family has b >= 4/3.
    Dual vector: y_m = tau deg(m) + 1/4 for m != G and y_G = (n_min - 9) tau.
    Returns (primal cost of the two-family mixture, dual value, dual feasible).
    """
    allm = frozenset(deg)
    pair = frozenset(m for m in deg if m != "G")
    primal = Fr(3, 4) * (1 + 8 * tau) + Fr(1, 4) * (1 + (n_min - 1) * tau)
    y = {m: (tau * deg[m] + Fr(1, 4)) if m != "G" else (n_min - 9) * tau for m in deg}
    dual_value = sum(weights[m] * y[m] for m in deg)
    feasible = True
    for k in range(1, len(deg) + 1):
        for s in itertools.combinations(sorted(deg), k):
            fs = frozenset(s)
            npts = sum(deg[m] for m in s)
            n_ext = npts
            if fs == pair:
                n_ext = npts + 1
            if fs == allm:
                n_ext = n_min
            lhs = sum(y[m] for m in s)
            if lhs > 1 + (n_ext - 1) * tau or lhs > Fr(4, 3) + (npts - Fr(4, 3)) * tau:
                feasible = False
    return primal, dual_value, feasible


def section_D():
    print("Section D: thresholds, mixture programme, cone lemma, permutation certificates")
    m_minus, m_plus = Fr(5, 64), Fr(13, 64)
    table = {64: (Fr(13, 4083), Fr(5, 4091)), 48: (Fr(13, 3059), Fr(5, 3067)), 22: (Fr(13, 1395), Fr(5, 1403)),
             18: (Fr(13, 1139), Fr(5, 1147)), 14: (Fr(13, 883), Fr(5, 891)), 32: (Fr(13, 2035), Fr(5, 2043)),
             13: (Fr(13, 819), Fr(5, 827)), 12: (Fr(13, 755), Fr(5, 763))}
    check("D.thresholds", all(threshold(m_plus, c) == v[0] and threshold(m_minus, c) == v[1] for c, v in table.items()))
    check("D.costs", 6 + Fr(48, 4) == 18 and 6 + Fr(32, 4) == 14 and 6 + Fr(28, 4) == 13 and 6 + Fr(24, 4) == 12 and 6 + Fr(64, 4) == 22)
    mutation("MUT.D.threshold_890", threshold(m_minus, 14) != Fr(5, 890))
    check("D.split_thresholds", threshold(Fr(1), 24) == Fr(1, 23) and threshold(Fr(1, 8), 24) == Fr(1, 191))
    # archive exponents: the rational Szpiro clause bounds the size by the conductor to the power (1+eps)/(1-5 eps)
    # with eps = 1/(n+6), which is hypothesis (V') at eta = 6 eps/(1-5 eps) = 6/(n+1); first indices below the thresholds
    eta_szp = lambda n: 6 * Fr(1, n + 6) / (1 - 5 * Fr(1, n + 6))
    check("D.archive_exponents", all(eta_szp(n) == Fr(6, n + 1) for n in range(2000))
          and eta_szp(1069) < Fr(5, 891) <= eta_szp(1068) and eta_szp(407) < Fr(13, 883) <= eta_szp(406))

    # mixture programme for L = x_C + x_F + y_G/4; marks are the five Galois orbits
    marks_w = {"c1": Fr(1), "c2": Fr(1), "c3": Fr(1), "F": Fr(1), "G": Fr(1, 4)}
    deg = {"c1": 1, "c2": 1, "c3": 2, "F": 4, "G": 16}

    def slopes(lemma_pair, lemma_all):
        out = {}
        for k in range(1, 6):
            for s in itertools.combinations(sorted(deg), k):
                fs = frozenset(s)
                npts = sum(deg[m] for m in s)
                extra = 0
                if fs == frozenset(["c1", "c2", "c3", "F"]):
                    extra = lemma_pair
                if fs == frozenset(deg):
                    extra = lemma_all
                out[fs] = npts + extra
        return out

    for name, margin in (("minus", m_minus), ("plus", m_plus)):
        for tau in (margin / 12, margin / 24, Fr(1, 4)):
            primal, dual, feas = lp_certificate(tau, slopes(1, 1), deg, marks_w)
            check("D.lp_floor_%s_tau_%s" % (name, tau), feas and primal == dual == 1 + 12 * tau,
                  "primal %s dual %s feasible %s" % (primal, dual, feas))
        check("D.lp_threshold_%s" % name, threshold(margin, 12) == margin / 12 / (1 - margin / 12))
    # without the cone lemma the certificate fails and a cheaper mixture exists
    primal, dual, feas = lp_certificate(m_minus / 12, slopes(1, 0), deg, marks_w)
    mutation("MUT.D.lp_slope23", (not feas) and primal < 1 + m_minus, "primal %s feasible %s" % (primal, feas))
    primal, dual, feas = lp_certificate(m_minus / 12, slopes(0, 1), deg, marks_w)
    mutation("MUT.D.lp_pair7", (not feas) and primal < 1 + m_minus, "primal %s feasible %s" % (primal, feas))

    # cone lemma: the orbifold (0; 4; oo^(k+1)) on the w-line has area (4k-1) pi/2
    idx = {k: plus_group_index(Fr(4 * k - 1, 2)) for k in (1, 2, 4, 5, 6)}
    check("D.cone_index", idx[2] == {2: 7, 26: 1} and idx[6] == {2: 23} and idx[1] == {2: 3, 10: 1}
          and idx[4] == {2: 15, 10: 5, 58: 1} and idx[5] == {2: 19, 74: 1}, "index tables %r" % (idx,))
    check("D.cone_parity", all(v[2] % 2 == 1 for v in idx.values()) and idx[4][10] % 2 == 1)
    # for every k the index is odd in every candidate group (it divides 4k-1), and level 2 always occurs
    allk = {k: plus_group_index(Fr(4 * k - 1, 2)) for k in range(1, 61)}
    check("D.cone_all_k", all(v.get(2) == 4 * k - 1 and all(i % 2 == 1 and (4 * k - 1) % i == 0 for i in v.values())
                              for k, v in allk.items()))
    # with a cone point of order two instead of four the index is even and the parity obstruction disappears
    idx2 = plus_group_index(Fr(2) * (-2 + Fr(1, 2) + 3))
    mutation("MUT.D.cone_order2", idx2.get(2, 1) % 2 == 0, "index %r" % (idx2,))
    # torsion in PGL_2(Q): an element of order n needs phi(n) <= 2
    phi = lambda n: sum(1 for i in range(1, n + 1) if math.gcd(i, n) == 1)
    check("D.torsion_orders", [n for n in range(1, 40) if phi(n) <= 2] == [1, 2, 3, 4, 6])
    mutation("MUT.D.order8", phi(8) > 2 and phi(16) > 2)

    # an involution on an odd number of points has a fixed point (indices 7, 23, and 5 inside G0(10)+)
    check("D.perm_parity", all(len(list(involutions(n, 0))) == 0 for n in (5, 7, 9)) and 23 % 2 == 1)
    # index-9 subgroups of PSL_2(Z) with one point of order two and none of order three:
    # x an involution with one fixed point, y of type 3^3; genus (3 - cusps)/2
    y0 = (1, 2, 0, 4, 5, 3, 7, 8, 6)
    passports, cusp_counts = {}, set()
    for xperm in involutions(9, 1):
        if not transitive([xperm, y0], 9):
            continue
        cyc = perm_cycles(tuple(xperm[y0[i]] for i in range(9)))
        cusp_counts.add(len(cyc))
        if len(cyc) == 3:
            passports[tuple(cyc)] = passports.get(tuple(cyc), 0) + 1
    check("D.index9_passports", cusp_counts <= {1, 3} and len(passports) > 0, "cusp counts %r" % (cusp_counts,))
    print("    index-9, genus 0, one point of order two: cusp-width triples and marked counts %r" % (passports,))

    # S1 chain: the z-line orbifold (0; 2; oo^3) has area 3 pi; indices in G0(N)+ over all squarefree N
    def plus_index_all(area_over_pi, limit=400):
        res = {}
        for n in range(1, limit + 1):
            m, primes, d, ok = n, [], 2, True
            while d * d <= m and ok:
                if m % d == 0:
                    m //= d
                    primes.append(d)
                    ok = m % d != 0
                d += 1
            if not ok:
                continue
            if m > 1:
                primes.append(m)
            area_plus = Fr(1, 3)
            for pr in primes:
                area_plus *= Fr(pr + 1, 2)
            idx_n = Fr(area_over_pi) / area_plus
            if idx_n.denominator == 1:
                res[n] = int(idx_n)
        return res
    s1idx = plus_index_all(3)
    check("D.s1_helling_candidates", s1idx == {1: 9, 2: 6, 5: 3, 6: 3, 10: 2, 17: 1, 22: 1, 30: 1}, "indices %r" % (s1idx,))
    # N = 5, 6: G0(N)+ = (0; 2,2,2; oo); a transitive action on 3 points with product of full cycle type 1^3
    # would need three involutions with exactly one fixed point in total, but each has an odd number
    check("D.s1_index3", all(sum(1 for i in range(3) if p[i] == i) % 2 == 1
                             for p in itertools.permutations(range(3)) if all(p[p[i]] == i for i in range(3))))
    # a wrong area (two cusps instead of three) changes the candidate list
    mutation("MUT.D.s1_area", plus_index_all(2) != s1idx)

    # counting floor (H1 and H2 only) and the floor with the cone lemma
    primal0, dual0, feas0 = lp_certificate(m_minus / 12, slopes(0, 0), deg, marks_w)
    check("D.counting_floor", primal0 == 1 + 11 * (m_minus / 12) and threshold(m_minus, 11) == Fr(5, 699) and threshold(m_minus, 10) == Fr(5, 635))

    # exact value of the programme: 1 + (6 + (n_min - 1)/4) tau for tau <= 1/36 and 25 <= n_min <= 33
    ok_exact = True
    for n_min in range(25, 34):
        for tau in (Fr(1, 36), m_minus / 14, m_plus / 14, m_plus / 12, Fr(1, 1000)):
            primal, dual, feas = lp_exact_certificate(tau, n_min, deg, marks_w)
            ok_exact = ok_exact and feas and primal == dual == 1 + (6 + Fr(n_min - 1, 4)) * tau
    check("D.lp_exact_value", ok_exact and 6 + Fr(33 - 1, 4) == 14 and 6 + Fr(25 - 1, 4) == 12 and m_plus / 12 <= Fr(1, 36))
    # above tau = 1/36 the certificate for n_min = 33 is no longer feasible
    primal, dual, feas = lp_exact_certificate(Fr(1, 30), 33, deg, marks_w)
    mutation("MUT.D.lp_exact_tau", not feas, "feasible %s" % feas)

    # split benchmark 16 + r^16 = c, target X + Y/2: block-level programme and the orbit-level counting bound
    def split_dual_ok(tau, y, sizes, exact_plus_one):
        for k in range(1, len(sizes) + 1):
            for s in itertools.combinations(sorted(sizes), k):
                npts = sum(sizes[m] for m in s)
                lhs = sum(y[m] for m in s)
                n_min = npts + (1 if exact_plus_one else 0)
                if lhs > 1 + (n_min - 1) * tau or lhs > Fr(4, 3) + (npts - Fr(4, 3)) * tau:
                    return False
        return True
    ok_split = True
    for tau in (Fr(1, 24), Fr(1, 192), Fr(1, 4)):
        yb = {"c": 1 + 16 * tau, "minus": 8 * tau, "plus": 8 * tau}
        val = yb["c"] + (yb["minus"] + yb["plus"]) / 2
        prim = Fr(1, 2) * (1 + 16 * tau) + Fr(1, 2) * (1 + 32 * tau)
        ok_split = ok_split and split_dual_ok(tau, yb, {"c": 16, "minus": 8, "plus": 8}, True) and val == prim == 1 + 24 * tau
        yo = {"c": 1 + 15 * tau, "q1": 4 * tau, "q2": 4 * tau, "q3": 4 * tau, "q4": 4 * tau}
        valo = yo["c"] + sum(yo[m] for m in ("q1", "q2", "q3", "q4")) / 2
        ok_split = ok_split and split_dual_ok(tau, yo, {"c": 16, "q1": 4, "q2": 4, "q3": 4, "q4": 4}, False) and valo == 1 + 23 * tau
    check("D.split_lp", ok_split and threshold(Fr(1), 23) == Fr(1, 22) and threshold(Fr(1, 8), 23) == Fr(1, 183))
    # the block-level certificate is not feasible without the cone lemma (it would allow cost 1 + 23 tau)
    tau = Fr(1, 24)
    mutation("MUT.D.split_no_cone", not split_dual_ok(tau, {"c": 1 + 16 * tau, "minus": 8 * tau, "plus": 8 * tau}, {"c": 16, "minus": 8, "plus": 8}, False))

    # Noether-type bounds: Buchweitz's semigroup (genus 16) has more than 3g-3 sums of two gaps, so the bound 3g-3
    # is false for non-Gorenstein ring lifts; the general bound 2c-3 (c the conductor) holds
    gaps = set(range(1, 13)) | {19, 21, 24, 25}
    nongaps = [n for n in range(1, 60) if n not in gaps]
    is_semigroup = all((a + b) not in gaps for a in nongaps for b in nongaps)
    sums = {a + b for a in gaps for b in gaps}
    cond = max(gaps) + 1
    check("D.buchweitz", is_semigroup and len(gaps) == 16 and len(sums) == 46 and 46 > 3 * 16 - 3 and len(sums) <= 2 * cond - 3 <= 4 * 16 - 3)
    check("D.universal_noether_threshold", [4 * g - 4 for g in (15, 65, 233)] == [56, 256, 928] and all(4 * g - 5 >= 3 * g - 3 for g in (2, 15, 65, 233)))
    mutation("MUT.D.buchweitz_gap", len({a + b for a in (gaps - {25}) | {13} for b in (gaps - {25}) | {13}}) != 46)


# ---------------------------------------------------------------------------
# Sections E, F, G: Front 2 (integral cusp-form lattices)
# ---------------------------------------------------------------------------
GP_F2 = r"""
default(parisizemax, 24*10^9);
default(threadsizemax, 3*10^9);
P = 2147483647;
\\ saturated lattice of S_2(Gamma_0(N)): columns = Z-basis, rows = coefficients a_1..a_B; saturation on a_1..a_Bs (Bs >= Sturm bound)
mkbasis(N, Bs, B) =
{ my(mf, M, Ms, As, U, A, g);
  mf = mfinit([N, 2], 1); g = mfdim(mf);
  M = mfcoefs(mf, B); M = M[2..B+1, ];
  Ms = M[1..Bs, ];
  As = mathnf(matrixqz(Ms*denominator(Ms), -2));
  U = matsolve(Ms[1..g, ], As[1..g, ]);
  A = M*U;
  if(denominator(A) != 1 || A[1..Bs, ] != As, error("extension not integral"));
  A;
}
\\ K1 chain: Delta_G = |det (a_n(f_j))_{n <= g}|, c_n = [Lambda_n : Lambda_{n-1}] for n > g
pivot(A) =
{ my(B, g, Mg, DG, H, cn = List(), n, d0, d1);
  [B, g] = matsize(A); Mg = A[1..g, ]; DG = abs(matdet(Mg));
  if(DG == 0, error("pivot set is not the prefix"));
  if(DG == 1, return([1, [], g]));
  H = mathnfmodid(Mg~, DG); d0 = matdet(H); n = g;
  while(d0 > 1 && n < B, n++;
    H = mathnfmodid(matconcat([H, A[n, ]~]), DG); d1 = matdet(H);
    if(d1 != d0, listput(cn, [n, d0/d1])); d0 = d1);
  [DG, Vec(cn), n];
}
gapsl(A, l) = my(cpl = matimagecompl(Mod(A~, l))); setminus([1..matsize(A)[1]], Set(Vec(cpl)));
gapchange(A, l) = my(g = matsize(A)[2], Gl = gapsl(A, l)); [setminus(Gl, [1..g]), setminus([1..g], Gl)];
issemi(G) = {my(mx = vecmax(G), S = setminus([1..mx], Set(G)), ok = 1); for(i = 1, #S, for(k = i, #S, if(S[i] + S[k] <= mx && setsearch(Set(G), S[i] + S[k]), ok = 0))); ok};
prodrow(u, v, Bc) = Vecrev(lift(Mod(Polrev(u), P)*Mod(Polrev(v), P)) % 'x^Bc, Bc);
samplerank(Vb, K, Bc) =
{ my(d = matsize(Vb)[2], M = matrix(K, Bc));
  for(k = 1, K,
    my(r1 = vector(d, i, random(21) - 10)~, r2 = vector(d, i, random(21) - 10)~);
    M[k, ] = prodrow(Vb*r1, Vb*r2, Bc));
  matrank(Mod(M, P));
}
allpairs(Vb, Bc) =
{ my(d = matsize(Vb)[2], M = matrix(d*(d+1)/2, Bc), k = 0, U);
  U = vector(d, i, Polrev(Vb[, i]));
  for(i = 1, d, for(j = i, d, k++; M[k, ] = Vecrev((U[i]*U[j]) % 'x^Bc, Bc)));
  M;
}
hecke(A, g, l) =
{ my(Y = matrix(g, g));
  for(n = 1, g, Y[n, ] = A[l*n, ] + if(n % l == 0, l*A[n/l, ], vector(g)));
  matsolve(A[1..g, ], Y);
}
\\ multiplicative relabel of a_{p0}: a'_{p0^k m} = a'_{p0^k} a_m with the good recurrence
relabel(h, p0, ap) =
{ my(B = #h, b = vector(64), hh = h, k, m);
  b[1] = 1; b[2] = ap; for(k = 2, 63, b[k+1] = ap*b[k] - p0*b[k-1]);
  for(n = 1, B, k = valuation(n, p0); if(k, m = n/p0^k; hh[n] = h[m]*b[k+1]));
  hh;
}
\\ rational newforms isolated by integer eigenvalues at the primes `good`: list of [coordinates, eigenvalues]
eigenlines(A, good) =
{ my(g = matsize(A)[2], Tm, cand, nf = List());
  Tm = vector(#good, i, hecke(A, g, good[i]));
  for(i = 1, #good, if(denominator(Tm[i]) != 1, error("Hecke matrix not integral")));
  if(#good > 1 && Tm[1]*Tm[2] != Tm[2]*Tm[1], error("Hecke matrices do not commute"));
  cand = List([[matid(g), []]]);
  for(i = 1, #good,
    my(l = good[i], bd = sqrtint(4*l), nxt = List());
    for(c = 1, #cand, my(Kc = cand[c][1], ev = cand[c][2]);
      for(a = -bd, bd,
        my(kk = matker((Tm[i] - a*matid(g))*Kc));
        if(#kk > 0, listput(nxt, [Kc*kk, concat(ev, [a])]))));
    cand = nxt);
  for(c = 1, #cand, if(matsize(cand[c][1])[2] == 1, listput(nf, cand[c])));
  [Vec(nf), Tm];
}
\\ for an eigenline: [h, V0 (saturated complement, coordinates), congruence number]
split(A, good, Tm, line) =
{ my(g = matsize(A)[2], xh = line[1][, 1], ev = line[2], h, im, V0, V0s);
  h = A*xh; xh = xh/h[1]; h = h/h[1];
  if(denominator(h) != 1 || denominator(xh) != 1, error("newform not integral"));
  im = matconcat(vector(#good, i, Tm[i] - ev[i]*matid(g)));
  V0 = matimage(im);
  if(matsize(V0)[2] != g - 1, error("complement has wrong dimension"));
  V0s = matrixqz(V0*denominator(V0), -2);
  [h, V0s, abs(matdet(matconcat([xh, V0s])))];
}
\\ modular degree of the optimal curve with the given a_p at `good` (curves supplied by the caller, checked here)
moddeg(curves, N, good, ev, weil) =
{ for(i = 1, #curves, my(E = ellinit(curves[i]));
    if(ellglobalred(E)[1] == N && vector(#good, k, ellap(E, good[k])) == ev,
      if(weil && ellweilcurve(E)[2][1] != [1, 1], error("curve is not optimal"));
      return(ellmoddegree(E))));
  -1;
}
\\ sextic criterion in genus 2: W^2 in Sym^6 V, W = f1 theta f2 - f2 theta f1; returns [first failing order, S, Delta_G]
ser(v) = my(B = #v); sum(n = 1, B, v[n]*q^n) + O(q^(B+1));
sextic(ha, hb) =
{ my(M2, e1, e2, f1, f2, W, s = vector(7), R, mon, L, dg, Mx = matconcat([ha, hb]));
  M2 = Mx[1..2, ];
  if(matdet(M2) == 0, return([-1, 0, 0]));
  L = matrixqz(Mx, -2); dg = abs(matdet(L[1..2, ]));
  e1 = Mx*(M2^(-1))[, 1]; e2 = Mx*(M2^(-1))[, 2];
  f1 = ser(e1); f2 = ser(e2);
  W = f1*(q*deriv(f2, q)) - f2*(q*deriv(f1, q));
  R = W^2;
  mon = vector(7, i, f1^(7-i)*f2^(i-1));
  for(i = 1, 7, s[i] = polcoef(R, 5 + i, q); R -= s[i]*mon[i]);
  [if(R == 0, 0, valuation(R, q)), Polrev(s, 'x), dg];
}
"""

GP_E = GP_F2 + r"""
{ my(A = mkbasis(37, 40, 110), M2, e1, e2, ha, hb, r, S, pv, v = List(), w = List(), wa = List(), wb = List());
  pv = pivot(A); print("@@E.pivot=", pv);
  M2 = A[1..2, ]; e1 = A*(M2^(-1))[, 1]; e2 = A*(M2^(-1))[, 2];
  hb = e1; ha = e1 - 2*e2;
  print("@@E.newforms=", [ha[1..8]~, hb[1..8]~]);
  print("@@E.multiplicative=", [ha[6] == ha[2]*ha[3], hb[15] == hb[3]*hb[5], ha[4] == ha[2]^2 - 2, hb[9] == hb[3]^2 - 3, ha[37]^2 == 1, hb[37]^2 == 1]);
  r = sextic(ha, hb); S = r[2];
  print("@@E.control=", [r[1], r[3]]);
  print("@@E.sextic=", S);
  print("@@E.sextic_disc=", abs(poldisc(S)) == 2^12*37^3);
  \\ ATT-1(i): every other integer value of a_3 in [-3, 3], for either newform
  for(c = -3, 3, if(c != hb[3], listput(v, sextic(ha, relabel(hb, 3, c))[1])));
  for(c = -3, 3, if(c != ha[3], listput(w, sextic(relabel(ha, 3, c), hb)[1])));
  print("@@MUT.E.a3_hb=", Vec(v)); print("@@MUT.E.a3_ha=", Vec(w));
  \\ thin-prime relabels
  forprime(p0 = 5, 43, if(p0 == 37, next);
    my(c = hb[p0] + if(abs(hb[p0] + 1) <= sqrtint(4*p0), 1, -1), c2 = ha[p0] + if(abs(ha[p0] + 1) <= sqrtint(4*p0), 1, -1));
    listput(wb, sextic(ha, relabel(hb, p0, c))[1]); listput(wa, sextic(relabel(ha, p0, c2), hb)[1]));
  print("@@MUT.E.relabel_hb=", Vec(wb)); print("@@MUT.E.relabel_ha=", Vec(wa));
  \\ point counts: the sextic curve has the Frobenius traces of the two newforms
  my(tr = List());
  forprime(l = 3, 23, my(cp = hyperellcharpoly(Mod(1, l)*S)); listput(tr, -polcoef(cp, 3) == ha[l] + hb[l]));
  print("@@E.traces=", Vec(tr));
}
"""

GP_LEVEL = GP_F2 + r"""
\\ caller sets N, Bs, B, good, relab, curves, KC and KV (numbers of eigenlines for congruence numbers and for the V0 rank),
\\ KD (number of sampled products for the control and decoy ranks; a decoy rank equal to KD is a lower bound),
\\ ALLP, INTEG, WEIL, LP (primes for the gap test)
{ my(A = mkbasis(N, Bs, B), g = matsize(A)[2], Bc = B - 2, K = 3*g + 40, A2, pv, el, nf, Tm, rk, sp, h, Vb, cg = List(), md = List(), rv = List(), dec = List(), gc = List());
  print("@@L.genus=", g);
  pv = pivot(A); print("@@L.pivot=", pv);
  print("@@L.chain_product=", prod(i = 1, #pv[2], pv[2][i][2]) == pv[1] && pv[3] <= 2*g - 1);
  for(i = 1, #LP, my(ch = gapchange(A, LP[i])); listput(gc, [LP[i], ch[1], ch[2], issemi(gapsl(A, LP[i])), pv[1] % LP[i] == 0]));
  print("@@L.gaps=", Vec(gc));
  \\ an index-two sublattice must change the pivot index
  A2 = A; A2[, 1] = 2*A2[, 1]; print("@@MUT.L.sublattice=", pivot(A2)[1] == pv[1]);
  rk = samplerank(A, K, Bc); print("@@L.noether_rank=", [rk, 3*g - 3]);
  el = eigenlines(A, good); nf = el[1]; Tm = el[2];
  print("@@L.eigenvalues=", vector(#nf, i, nf[i][2]));
  for(i = 1, min(#nf, KC),
    sp = split(A, good, Tm, nf[i]);
    listput(cg, sp[3]); listput(md, moddeg(curves, N, good, nf[i][2], WEIL));
    if(i <= KV, listput(rv, samplerank(A*sp[2], K, Bc)));
    if(i == 1, h = sp[1]; Vb = A*sp[2]));
  print("@@L.congruence=", Vec(cg)); print("@@L.moddeg=", Vec(md)); print("@@L.v0_rank=", [Vec(rv), 2*g]);
  \\ control and decoys: V0 + Q h' with h' a multiplicative relabel of h
  print("@@L.control_rank=", samplerank(matconcat([Vb, h]), KD, Bc));
  for(i = 1, #relab,
    my(p0 = relab[i], ap = h[p0], apn = if(abs(ap + 1) <= sqrtint(4*p0), ap + 1, ap - 1));
    listput(dec, samplerank(matconcat([Vb, relabel(h, p0, apn)]), KD, Bc)));
  print("@@MUT.L.decoy_rank=", Vec(dec));
  if(ALLP,
    my(M = allpairs(A, min(Bc, 420)), H, S, T);
    print("@@L.modl_ranks=", vector(8, i, my(l = [2,3,5,7,11,13,17,19][i]); [l, matrank(Mod(M, l))]));
    if(INTEG,
      H = mathnf(M~); S = matrixqz(H, -2); T = matinverseimage(S, H);
      print("@@L.noether_index=", abs(matdet(T)))));
}
"""

LEVELS = {
    110: dict(Bs=200, B=420, good="[3, 7, 13]", relab="[3, 7, 101]", KV=3, ALLP=1, INTEG=1, WEIL=1, LP="[2, 3, 5, 7, 11, 13]",
              curves="[[1,1,1,10,-45], [1,0,0,-1,1], [1,0,1,-89,316]]",
              genus="15", pivot="[6, [[16, 6]], 16]",
              gaps="[[2, [16], [14], 1, 1], [3, [16], [15], 1, 1], [5, [], [], 1, 0], [7, [], [], 1, 0], [11, [], [], 1, 0], [13, [], [], 1, 0]]",
              noether="[42, 42]", eigen="[[-1, 3, -6], [1, -1, 2], [1, 5, 2]]", cong=[20, 4, 28], KC=3, KD=85, control="42", decoy=[57, 57, 57],
              modl="[[2, 40], [3, 42], [5, 42], [7, 42], [11, 29], [13, 42], [17, 42], [19, 42]]",
              index="138090848575724"),
    330: dict(Bs=400, B=1000, good="[7, 13]", relab="[7, 101]", KV=3, ALLP=1, INTEG=0, WEIL=1, LP="[2, 3, 5, 7, 11, 13, 1153]",
              curves="[[1,1,0,-22,-44], [1,1,1,255,255], [1,1,1,-40266,2921559]]",
              genus="65", pivot="[34590, [[66, 2306], [67, 5], [68, 3]], 68]",
              gaps="[[2, [66], [64], 1, 1], [3, [68], [65], 1, 1], [5, [67], [65], 1, 1], [7, [], [], 1, 0], [11, [], [], 1, 0], [13, [], [], 1, 0], [1153, [66], [65], 1, 1]]",
              noether="[192, 192]", eigen="[[-4, -2], [0, 6], [4, 2]]", cong=[64, 192, 2240], KC=3, KD=262, control="192", decoy=[257, 257],
              modl="[[2, 185], [3, 184], [5, 192], [7, 192], [11, 191], [13, 192], [17, 192], [19, 192]]",
              index=None),
    1218: dict(Bs=1100, B=3100, good="[5, 11, 13]", relab="[5]", KV=1, ALLP=0, INTEG=0, WEIL=0, LP="[2, 3, 5, 7, 71, 173]",
               curves="[[1,1,0,1099,159789], [1,1,0,-9,-27], [1,1,1,168241,-48136363], [1,1,1,-441,3831], [1,1,1,-203,-3463],"
                      " [1,0,0,-707,-6975], [1,0,0,-4171027,-4433376223], [1,0,0,-42,102], [1,0,0,45,-99], [1,0,0,-133,833]]",
               genus="233",
               pivot="[5038564395462599872230687345294613166782386977328, [[234, 5038564395462599872230687345294613166782386977328]], 234]",
               gaps="[[2, [234], [232], 1, 1], [3, [234], [232], 1, 1], [5, [], [], 1, 0], [7, [], [], 1, 0], [71, [234], [233], 1, 1], [173, [234], [233], 1, 1]]",
               noether="[696, 696]",
               eigen="[[-4, 4, 0], [-2, 1, -5], [-2, 3, -1], [0, -4, -4], [0, 0, 2], [2, -5, 3], [2, 1, 1], [2, 4, -6], [2, 4, 6], [4, 0, 2]]",
               cong=[576, 3080, 19656, 960, 480, 216, 120, 120960, 1152, 864], KC=3, KD=934, control="696", decoy=[929],
               modl=None, index=None),
}


def section_E():
    print("Section E: level 37 (genus 2), sextic criterion")
    r = run_gp(GP_E)
    expect(r, "E.pivot", "[1, [], 2]")
    expect(r, "E.newforms", "[[1, -2, -3, 2, -2, 6, -1, 0], [1, 0, 1, -2, 0, 0, -1, 0]]")
    expect(r, "E.multiplicative", "[1, 1, 1, 1, 1, 1]")
    expect(r, "E.control", "[0, 1]")
    expect(r, "E.sextic", "-4*x^6 + 12*x^5 - 24*x^4 + 28*x^3 - 20*x^2 + 8*x + 1")
    expect(r, "E.sextic_disc", "1")
    expect(r, "E.traces", "[1, 1, 1, 1, 1, 1, 1, 1]")
    # a mutated lattice is rejected when the sextic identity fails at a finite order (0 means: no failure)
    for key, want in (("MUT.E.a3_hb", "[13, 13, 13, 13, 13, 13]"), ("MUT.E.a3_ha", "[13, 13, 13, 13, 13, 13]"),
                      ("MUT.E.relabel_hb", "[13, 13, 15, 17, 21, 23, 27, 33, 35, 45, 47]"),
                      ("MUT.E.relabel_ha", "[13, 13, 15, 17, 21, 23, 27, 33, 35, 45, 47]")):
        got = r.get(key)
        mutation(key, got == want, "got %r, want %r" % (got, want))


def section_level(n, deep=False):
    cfg = LEVELS[n]
    print("Section %s: level %d" % ("F" if n == 110 else "G", n))
    kc, kv = (10, 10) if deep else (cfg["KC"], cfg["KV"])
    head = "N = %d; Bs = %d; B = %d; good = %s; relab = %s; curves = %s; KC = %d; KV = %d; KD = %d; ALLP = %d; INTEG = %d; WEIL = %d; LP = %s;\n" % (
        n, cfg["Bs"], cfg["B"], cfg["good"], cfg["relab"], cfg["curves"], kc, kv, cfg["KD"], cfg["ALLP"], cfg["INTEG"], cfg["WEIL"], cfg["LP"])
    r = run_gp(head + GP_LEVEL, timeout=6 * 3600)
    pre = "L%d." % n
    expect(r, "L.genus", cfg["genus"], pre + "genus")
    expect(r, "L.pivot", cfg["pivot"], pre + "pivot")
    expect(r, "L.chain_product", "1", pre + "chain_product")
    expect(r, "L.gaps", cfg["gaps"], pre + "gaps")
    expect(r, "L.noether_rank", cfg["noether"], pre + "noether_rank")
    expect(r, "L.eigenvalues", cfg["eigen"], pre + "eigenvalues")
    cong = cfg["cong"][:kc]
    expect(r, "L.congruence", str(cong), pre + "congruence")
    expect(r, "L.moddeg", str(cong), pre + "moddeg_equals_congruence")
    g = int(cfg["genus"])
    expect(r, "L.v0_rank", "[%s, %d]" % (str([3 * g - 3] * min(kv, len(cfg["cong"]))), 2 * g), pre + "v0_rank")
    expect(r, "L.control_rank", cfg["control"], pre + "control_rank")
    if cfg["modl"]:
        expect(r, "L.modl_ranks", cfg["modl"], pre + "modl_ranks")
    if cfg["index"]:
        expect(r, "L.noether_index", cfg["index"], pre + "noether_index")
        mutation("MUT.L%d.noether_index" % n, r.get("L.noether_index") != str(2 ** 2 * 11 ** 12))
    reject(r, "MUT.L.sublattice", "1", "MUT.L%d.sublattice" % n)
    got = r.get("MUT.L.decoy_rank")
    want = "[" + ", ".join(str(v) for v in cfg["decoy"]) + "]"
    # the decoy rank is 4g-3 (sampled with KD > 4g-3 products): above 3g-3 and above the universal bound 4g-5
    mutation("MUT.L%d.decoy_rank" % n, got == want and all(v == 4 * g - 3 for v in cfg["decoy"]), "got %r, want %r" % (got, want))
    if n == 110:
        # a wrong claim for the gap sequence modulo 3 (the generic sequence 1..15) is rejected
        mutation("MUT.L110.gaps_mod3", "[3, [], [], 1, 1]" not in (r.get("L.gaps") or "[3, [], [], 1, 1]"))


# ---------------------------------------------------------------------------
# Section I: Front 1 (isotrivial receiver, moving family, S1b chain, local characters)
# ---------------------------------------------------------------------------
GP_I = r"""
default(parisizemax, 2*10^9);
u = 'u;
iso(c) = ellinit([0, 0, 0, -(1-u^4), c]).j == 1728;
{ my(E1 = ellinit([0, 0, 0, -(1-u^4), 0]), EL = ellinit([0, -(1+u^4), 0, u^4, 0]));
  print("@@I.isotrivial=", iso(0)); print("@@MUT.I.isotrivial=", iso(u));
  print("@@I.section=", ellisoncurve(E1, [1, u^2]));
  \\ Legendre family at lambda = u^4: cusps 0, oo and the four roots of u^4 - 1; extremal (j-degree 6*(6-2))
  print("@@I.legendre=", [EL.disc == 16*u^8*(u^4-1)^2, EL.j == 256*(u^8-u^4+1)^3/(u^8*(u^4-1)^2),
     max(poldegree(numerator(EL.j)), poldegree(denominator(EL.j))) == 6*(6-2), poldegree(gcd(EL.c4, EL.disc)) == 0]) }
\\ S1b chain at n = p^k: N0 = n^4 - 1 = 2^nu A B^2 C^3 U^4, Frey curve of 1 + N0 = n^4
s1b(n, c) =
{ my(N0 = n^4-1, nu = valuation(N0, 2), od = N0 >> nu, f = factor(od), LA = 0., LB = 0., LC = 0., E, NE, f2, eta, tau, lhs, rhs, radn);
  for(i = 1, matsize(f)[1], my(l = f[i,1], r = f[i,2] % 4);
    if(r == 1, LA += log(l)); if(r == 2, LB += log(l)); if(r == 3, LC += log(l)));
  E = ellinit([0, N0-1, 0, -N0, 0]);
  NE = ellglobalred(E)[1]; f2 = valuation(NE, 2);
  eta = 4*log(n)/log(NE) - 1; tau = eta/(1+eta);
  radn = factorback(factor(n)[, 1]);
  lhs = 3*LA + 2*LB + 3*LC;
  rhs = (c - 16*tau)*log(n) - 4*log(radn) + (nu - 4*f2)*log(2);
  [NE == 2^f2*radn*factorback(f[, 1]), f2 <= 8, lhs >= rhs - 1e-9];
}
{ my(L = [3, 5, 7, 9, 11, 13, 17, 25, 27, 49, 81, 125, 343], ok = 1, okm = 1);
  for(i = 1, #L, if(s1b(L[i], 12) != [1, 1, 1], ok = 0); if(s1b(L[i], 14)[3] != 1, okm = 0));
  print("@@I.s1b_chain=", ok); print("@@MUT.I.s1b_chain14=", okm) }
\\ local character.  m = order of R modulo p, Q = mR lies in the formal group, e_p(R) = v_p(z(Q)), z = -x/y.
\\ Isometry: v_p(log Q) = e_p(R), hence v_p(Log R) = e_p(R) - v_p(m) for Log R = log(Q)/m; additivity: log(3Q) = 3 log Q.
loc(a4, R, sh) =
{ my(E = ellinit([0, 0, 0, a4, 0]), ok = 0, tot = 0, lin = 1);
  forprime(pp = 7, 120, if(pp % 4 != 1 || E.disc % pp == 0, next);
    my(Ep = ellinit([0, 0, 0, a4, 0]*Mod(1, pp)), m, Q, ev, lg);
    m = ellorder(Ep, R*Mod(1, pp));
    Q = ellmul(E, R, m);
    ev = valuation(-Q[1]/Q[2], pp);
    lg = ellpadiclog(E, pp, 10, Q);
    tot++;
    if(valuation(lg, pp) == ev + sh && m % pp != 0, ok++);
    if(valuation(ellpadiclog(E, pp, 10, ellmul(E, Q, 3)) - 3*lg, pp) < 6, lin = 0));
  [ok, tot, lin];
}
print("@@I.local_u2=", loc(15, [1, 4], 0)); print("@@I.local_u3=", loc(80, [1, 9], 0));
print("@@MUT.I.local_shift=", loc(15, [1, 4], 1));
"""


def section_I():
    print("Section I: Front 1")
    r = run_gp(GP_I)
    expect(r, "I.isotrivial", "1")
    expect(r, "I.section", "1")
    expect(r, "I.legendre", "[1, 1, 1, 1]")
    expect(r, "I.s1b_chain", "1")
    for key in ("I.local_u2", "I.local_u3"):
        got = r.get(key)
        ok = False
        if got:
            a, b, c = [int(v) for v in got.strip("[]").split(",")]
            ok = (a == b and b >= 8 and c == 1)
        check(key, ok, "got %r" % (got,))
    reject(r, "MUT.I.isotrivial", "1")
    reject(r, "MUT.I.s1b_chain14", "1")
    got = r.get("MUT.I.local_shift")
    rej = False
    if got:
        a, b, c = [int(v) for v in got.strip("[]").split(",")]
        rej = a < b
    mutation("MUT.I.local_shift", rej, "got %r" % (got,))


def main():
    ap = argparse.ArgumentParser(description="Verifier for the round-2 discovery report (KS carrier, Krichever/Noether, Frey pencil).")
    ap.add_argument("--full", action="store_true", help="add S5, levels 330 and 1218, and a slow nine-cusp chunk")
    ap.add_argument("--nine-all", action="store_true", help="recompute the complete nine-cusp search")
    ap.add_argument("--jobs", type=int, default=4, help="parallel gp processes for --nine-all")
    ap.add_argument("--deep", action="store_true", help="with --full: all ten rational eigenlines at level 1218")
    ap.add_argument("--only", default="", help="comma-separated section letters (A,B,C,D,E,F,G,I)")
    args = ap.parse_args()
    if shutil.which("gp") is None:
        print("gp (PARI/GP) not found on PATH")
        return 2
    t0 = time.time()
    plan = [("A", section_A), ("B", section_B), ("C", lambda: section_C(args.full)), ("D", section_D),
            ("E", section_E), ("F", lambda: section_level(110))]
    if args.full:
        plan += [("G", lambda: (section_level(330), section_level(1218, args.deep)))]
    plan += [("I", section_I)]
    only = set(x.strip().upper() for x in args.only.split(",") if x.strip())
    for name, fn in plan:
        if only and name not in only:
            continue
        t1 = time.time()
        fn()
        print("  section %s: %.1f s" % (name, time.time() - t1))
    if args.nine_all:
        nine_all(args.jobs)
    bad_checks = [c for c in CHECKS if not c[1]]
    bad_muts = [m for m in MUTATIONS if not m[1]]
    distinct = len(set(m[0] for m in MUTATIONS))
    print("SUMMARY checks passed %d/%d; mutations rejected %d/%d (distinct identifiers %d); mode=%s%s; %.0f s" % (
        len(CHECKS) - len(bad_checks), len(CHECKS), len(MUTATIONS) - len(bad_muts), len(MUTATIONS), distinct,
        ("full" if args.full else "default") + ("+deep" if args.full and args.deep else ""),
        "+nine-all" if args.nine_all else "", time.time() - t0))
    for c in bad_checks:
        print("FAILED CHECK %s: %s" % (c[0], c[2]))
    for m in bad_muts:
        print("MUTATION NOT REJECTED %s: %s" % (m[0], m[2]))
    full_default = not only
    if bad_checks or bad_muts:
        return 1
    if full_default and distinct < 18:
        print("fewer than 18 distinct mutations were exercised")
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
