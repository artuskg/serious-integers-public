"""Exact primal and dual infimum certificates for 66 single-block erasures."""
from fractions import Fraction as F
from pathlib import Path
import json
from frame_r10 import M,base,ck,cols,smith

ROOT=Path(__file__).resolve().parents[1]


def proposal(R,T):
    # Only needed for discovery. No floating result enters the verifier.
    import numpy as np
    from scipy.optimize import linprog
    m=R.ncols()
    eq=np.c_[np.array(R.tolist(),float),np.zeros(R.nrows())]
    ub=np.c_[np.r_[np.eye(m),-np.eye(m)],-np.ones(2*m)]
    fit=linprog([0.]*m+[1.],ub,np.zeros(2*m),eq,np.array(T.entries(),float),
                bounds=(None,None),options={'dual_feasibility_tolerance':1e-9,
                                          'primal_feasibility_tolerance':1e-9})
    ck(fit.success,'discovery')
    return ''.join('0' if abs(u)<fit.fun-1e-7 else '+' if u>0 else '-' for u in fit.x[:-1])


def certify(A,T,j,signs):
    R=cols(A,[i for i in range(66) if i!=j])
    ck(smith(R)==[1]*19,'erasure index')
    signs=signs if signs is not None else proposal(R,T)
    ck(len(signs)==65 and set(signs)<=set('+-0') and signs.count('0')==18,'pattern')
    J=[i for i,h in enumerate(signs) if h=='0']
    x=M([[{'-':-1,'+':1,'0':0}[h]] for h in signs])
    B=M([*cols(R,J).transpose().tolist(),(R*x).entries()]).transpose()
    ck(B.det()!=0,'primal basis')
    C=B.inv()
    y=C*T
    t=y[18,0]
    trial=x*t
    for a,i in enumerate(J):
        trial[i,0]=y[a,0]
    w=M([C.tolist()[-1]])
    ck(t>1 and max(abs(u) for u in trial.entries())==t and R*trial==T,'primal')
    ck((w*T)[0,0]==t and sum(abs(u) for u in (w*R).entries())==1,'dual')
    return [signs,str(t)]


def run(sector,data=None):
    g,v,A,u,T,tail=base(sector)
    rows=[certify(A,T,j,data['cuts'][j][0] if data else None) for j in range(66)]
    ss=sorted((F(v),j) for j,(s,v) in enumerate(rows))
    return dict(cuts=rows,minimum=ss[0][1],maximum=ss[-1][1])


if __name__=='__main__':
    d=json.loads((ROOT/'sector_r10.json').read_text())
    obj=run(d,json.loads((ROOT/'erasures_r10.json').read_text()))
    print([(obj[i],obj['cuts'][obj[i]][1]) for i in ('minimum','maximum')])
    (ROOT/'erasures_r10.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
