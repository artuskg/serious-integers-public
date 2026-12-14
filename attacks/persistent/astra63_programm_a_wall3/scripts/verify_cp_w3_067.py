#!/usr/bin/env python3
"""Exact ray modulus, Artin classes and class-field discriminant for the 389 witness."""
import argparse
import subprocess

GP = r"""
{
  E=ellinit([0,1,1,-2,0]);
  if(E.disc!=389 || ellap(E,3)%3==0,error("ordinary test"));
  T=polresultant(elldivpol(E,3),y^2+3*(4*x^3+4*x^2-8*x+1),x);
  B=bnfinit(polredbest(T),1);
  if(B.disc!=-3^7*389^4 || B.cyc!=[3],error("wrong functional field"));
  dec=idealprimedec(B,3); ram=select(w->w.e>1,dec);
  if(#ram!=1 || ram[1].e!=6 || ram[1].f!=1,error("wrong local split"));
  w=ram[1];
  if(bnrinit(B,w,1).cyc!=[3],error("unexpected tame congruence class"));
  R=bnrinit(B,idealpow(B,w,2),1);
  if(R.cyc!=[3,3],error("wrong wild layer"));
  D=bnrdisc(R,,,2);
  if(D==0 || D[1]!=72 || D[2]!=18 || D[3]!=-3^75*389^36,error("ray different"));
  autos=nfgaloisconj(B.nf);
  if(#autos!=2,error("missing sign automorphism"));
  tau=select(u->poldegree(u)>1,autos)[1];
  s=idealprimedec(B,73);
  v=vector(#s,i,bnrisprincipal(R,s[i],0));
  vt=vector(#s,i,bnrisprincipal(R,nfgaloisapply(B,tau,s[i]),0));
  if(#Set(v)!=8 || setsearch(Set(v),[0,0]~) || Mat(v+vt)%3!=matrix(2,8),
    error("sign action or Artin witnesses"));
  print("389: ray invariants ",R.cyc,", degree / real places ",D[1]," / ",D[2])
}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--self-test", required=True, action="store_true")
    parser.parse_args()
    proc = subprocess.run(["gp", "-fq", "-s", "192000000"], input=GP, text=True,
                          capture_output=True, check=True)
    if proc.stderr.strip() or proc.stdout.strip() != (
            "389: ray invariants [3, 3], degree / real places 72 / 18"):
        raise ValueError(proc.stderr + proc.stdout)
    print(proc.stdout.strip())


if __name__ == "__main__":
    main()
