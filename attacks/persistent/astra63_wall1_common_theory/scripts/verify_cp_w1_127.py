"""Exact marked support, discriminant and tame charge on PARI fields."""

from math import lcm, comb
from subprocess import run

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


gp = r"""
batch()={
  my(nf,g,m,dec,u,e,f,A,B,t,pol,c,z);
  for(n=2,9,
    for(i=1,9,
      for(j=0,2,
        pol=x^n+j*x-prime(i);
        if(!polisirreducible(pol),next);
        nf=nfinit(pol);
        for(b=1,6,
          c=nf.disc;
          z=Mod(x,pol)/b;
          m=abs(6*b*c*subst(pol,x,0)*subst(pol,x,b));
          print("N ",n," ",abs(c));
          g=factor(m)[,1];
          for(h=1,#g,
            t=g[h];
            dec=idealprimedec(nf,t);
            for(l=1,#dec,
              u=dec[l]; e=u.e; f=u.f;
              A=idealval(nf,z,u); B=idealval(nf,1-z,u);
              print("P ",t," ",e," ",f," ",A," ",B);
            );
          );
        );
      );
    );
  );
  print("END");
}
batch()
"""
proc = run(["gp","-fq"],input=gp,text=True,capture_output=True,timeout=120)
check(proc.returncode == 0 and not proc.stderr)
data = {}
models = places = wild = poles = 0


def vp(n,p):
    i = 0
    while n%p == 0:
        i += 1
        n //= p
    return i


def compute(k,disc,data):
    global places,wild,poles
    Bprod = Rprod = Tprod = Xprod = Yprod = 1
    local_excess = 1
    for p,items in data.items():
        check(sum(e*f for e,f,_,_ in items) == k)
        v = vp(disc,p)
        low = sum((e-1)*f for e,f,_,_ in items)
        high = low+sum(f*e*vp(e,p) for e,f,_,_ in items)
        check(low <= v <= high)
        if v>low:
            wild += 1
            kill(v == low)
        local_excess *= p**(v-low)
        for e,f,a,b in items:
            places += 1
            flag = e>1 or a<0 or (a>0 and a%3) or (b>0 and b%2)
            mark = int(a!=0 or b!=0)
            Rprod *= p**(f*mark)
            Tprod *= p**(f*(e-1))
            Xprod *= p**(f*max(a,0))
            Yprod *= p**(f*max(b,0))
            if p>3 and flag:
                Bprod *= p**(e*f)
                check(mark+e-1 <= e)
                if mark and e>1:
                    kill(mark+e-1 <= 1)
            if p>3 and not flag:
                check(6*mark <= 2*max(a,0)+3*max(b,0))
            if a<0:
                poles += 1
                check(b == a)
    check(Tprod*local_excess == disc)
    check(lcm(*range(1,k+1))**k % local_excess == 0)
    check((Rprod*Tprod)**6 <= Xprod**2*Yprod**3*(6**k*Bprod)**6)
    check(disc <= Bprod*(6*lcm(*range(1,k+1)))**k)


for line in proc.stdout.splitlines():
    row = line.split()
    if row[0] in ("N","END"):
        if data:
            compute(k,disc,data)
            models += 1
        if row[0]=="END":
            break
        k,disc = map(int,row[1:])
        data = {}
    else:
        check(row[0]=="P")
        p,e,f,a,b = map(int,row[1:])
        data.setdefault(p,[]).append((e,f,a,b))
check(proc.stdout.rstrip().endswith("END"))
check(models>=600 and wild and poles)
print("marked models",models,"places",places,"wild rational primes",wild,"poles",poles)
r0 = 1
for n in range(1,1601):
    r1 = lcm(r0,n)
    check(r1 < 2**(4*n))
    if n%2 == 0:
        ratio = r1//lcm(*range(1,n//2+1))
        check(comb(n,n//2)%ratio == 0)
    r0 = r1

print(f"PASS {checks} exact checks, {kills} adversarial mutations killed")
