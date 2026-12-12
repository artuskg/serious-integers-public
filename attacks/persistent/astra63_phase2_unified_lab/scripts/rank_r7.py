"""Baker-Harman component budget, endpoint arithmetic, two actual prime-sampling scales."""
from fractions import Fraction as F
from flint import arb as A,ctx
from sympy import isprime
from pathlib import Path
import json,subprocess
from brox_r7 import HERE,scales,ck

def cost():
    ctx.prec=240
    data=[241000,2000,40]
    u=A(data[0]-data[1]+data[2])/1000000
    def end(t):
        a=3-A('2.4')*((t-A(1)/2)/8).exp()
        return [scales(a,24),scales((9-a)/10,24)]
    new=end(u);old=end(A('0.2391'))
    ck(new[1][1]<old[1][0] and 400*old[1][1]<333*10**24,'endpoint')
    def charge(s):return u+8*(A('2.4')/(3-A(s))).log()
    ck(charge('0.67702489')<A(1)/2<charge('0.67702490'),'bracket')
    a=F(677024,10**6);x=F(999999,10**6);b=F(832298,10**6)
    d=1-b;theta=F(677022,10**6)
    slack=[theta-(10*d-1),theta-(3*d-F(1,2)),x-1+a-theta,2*x-1-3*(1-a)]
    ck(min(slack)>0 and charge('0.677024')<A(1)/2,'margins')
    return {'components':data,'new':new,'old':old,'margins':list(map(str,slack)),
            'charge':[scales(charge(s),24) for s in ('0.67702489','0.67702490')]}
def counts(saved=False):
    src=HERE/'scripts/sample_r7.cc'
    root=HERE/'partial';root.mkdir(exist_ok=True)
    if saved:
        lines=(root/'both.txt').read_text()
    else:
        exe=root/'sample_active'
        subprocess.run(['g++','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
        lines=subprocess.check_output([str(exe)],text=True)
    return [list(map(int,v.split())) for v in lines.splitlines()]
def analyze(tab):
    ctx.prec=240
    cut=[int((A(2).log()*i*A('0.67702')).exp().floor().unique_fmpz()) for i in (30,31,32)]
    ck(cut==[1300468,2079232,3324348],'powers')
    margins=[]
    ck(len(tab)==8,'test count')
    for i in range(2):
        part=tab[4*i:4*i+4]
        for j,(q,color,m,n,total) in enumerate(part):
            r=(q-1)//2
            ck(isprime(q) and isprime(r) and (r%4)==1+2*(j//2) and color==j%2 and q>2**(30+i)
               and q<2**(31+i) and cut[i]**2>2**(30+i),'upper')
            ck(part[j^1][0]==q and total==sum(part[j^1][2:4])+m+n and total==part[0][-1],'totals')
            ck(q<2**32 and 2*cut[i+1]<r,'size')
        margins.append(min(min(v[2:4]) for v in part)-2*cut[i+1])
    ck(margins[0]<0<margins[1],'finite transition')
    return cut,margins
def run(saved=False):
    v=cost();tab=counts(saved)
    cut,margin=analyze(tab)
    return dict(v,samples=tab,cut=cut,slack=margin)
if __name__=='__main__':
    x=run((HERE/'partial/both.txt').exists())
    (HERE/'rank_r7.json').write_text(json.dumps(x,separators=(',',':'))+'\n')
    print(x)
