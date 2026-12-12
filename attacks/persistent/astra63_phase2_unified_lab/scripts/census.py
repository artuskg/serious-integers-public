#!/usr/bin/env python3
"""Exact saturated modular-symbol cups; one atomic resumable result per level. Requires GP with elldata."""
import argparse, subprocess, pathlib, json, concurrent.futures, sys
ROOT=pathlib.Path(__file__).resolve().parent.parent
# Period scales in msfromell are discarded. The plane alone is used.
GP=r'''
default(parisizemax,3000000000);
run(N)={
 my(V=ellsearch(N),Z=List(),names=List(),E,M,X,L,H,C,D,g,plus,minus,diag,flags,disc,H0,I,J,paths,full);
 for(i=1,#V,
   my(nm=V[i][1],v=Vec(nm));while(#v&&v[#v]>="0"&&v[#v]<="9",v=vecextract(v,Str("1..",#v-1)));
   my(name=concat(v));if(setsearch(Set(Vec(names)),name),next);listput(names,name);
   E=ellinit(V[i][2]);if(ellglobalred(E)[1]!=N,error("conductor"));
   [M,X]=msfromell(E);H=Mat([X[1],X[2]]);L=mslattice(M,H);
   paths=mspathgens(M)[1];full=matrix(#paths,2,r,j,mseval(M,L[,j],paths[r]));
   if(matsize(L)[2]!=2||msissymbol(M,full)!=[1,1],error("rank or symbol"));
   if(mshecke(M,2)*L!=ellap(E,2)*L,error("T2"));
   C=mspetersson(M,L);D=abs(C[1,2]);if(C!=-C~||D<1||type(D)!="t_INT",error("cross cup"));
   I=matinverseimage(L,H);if(L*I!=H,error("plane"));
   for(j=1,2,I[,j]=I[,j]/content(I[,j]));
   J=abs(matdet(I));if(J!=1&&J!=2,error("axes index"));
   H0=H/1;for(j=1,2,H0[,j]=H[,j]/content(H[,j]));
   diag=abs(matdet(matinverseimage(L,H0)));if(type(diag)!="t_INT",error("relative axes"));
   g=(msdim(M)-2^omega(N)+1)/2;
   flags=vector(#factor(N)[,1],j,-ellap(E,factor(N)[j,1]));
   if(vecmax(abs(flags))>1||vecmin(abs(flags))!=1,error("sign"));
   listput(Z,[name,Vec(V[i][2]),D,J,diag,flags,vector(4,j,ellap(E,prime(j)))]);
 );if(!#V,g=0);print([N,g,Vec(Z)]);
}
'''
def gp(src):
    p=subprocess.run(['gp','-fq','-s','128M'],input=src,text=True,capture_output=True,timeout=360)
    if p.returncode or any('***' in line and 'Warning:' not in line for line in p.stderr.splitlines()) or not p.stdout.strip(): raise RuntimeError((p.stderr[-1200:],p.stdout[:400]))
    return json.loads(p.stdout.strip())
def levels(a,b): return gp(f'print(select(n->issquarefree(n)&&#ellsearch(n)>0,vector({b-a+1},i,i+{a-1})))\n')
def compute(n): return gp(GP+f'run({n})\n')
def main():
    ap=argparse.ArgumentParser(); ap.add_argument('--first',type=int,default=30);ap.add_argument('--last',type=int,default=2534);ap.add_argument('--jobs',type=int,default=5);ap.add_argument('--out',default='cups.json');a=ap.parse_args()
    cache=ROOT/'partial';cache.mkdir(exist_ok=True);ns=levels(a.first,a.last)
    def one(n):
        path=cache/f'cup{n}.json'
        if path.exists(): return json.loads(path.read_text())
        z=compute(n); path.with_suffix('.part').write_text(json.dumps(z)+'\n');path.with_suffix('.part').replace(path);return z
    with concurrent.futures.ThreadPoolExecutor(a.jobs) as ex:
        rows=[]
        for i,z in enumerate(ex.map(one,ns)):
            rows.append(z)
            if not i%50: print('levels',i+1,'through',z[0],flush=True)
    (ROOT/a.out).write_text('[\n'+',\n'.join(json.dumps(z,separators=(',',':')) for z in rows)+'\n]\n')
    print('levels/classes',len(rows),sum(len(z[2]) for z in rows))
if __name__=='__main__': main()
