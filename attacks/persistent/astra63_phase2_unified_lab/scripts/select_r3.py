#!/usr/bin/env python3
"""Regenerate Round 3 adaptive selectors. Heuristic only. GP, elldata, NumPy.
Use OPENBLAS_NUM_THREADS=1. The independent matrix replay needs no search.
"""
from concurrent.futures import ProcessPoolExecutor
import json
import numpy as np
import wide, select_r2 as s
from verify_r3 import TARGETS, ROOT

C=ROOT/'r3partial'
C.mkdir(exist_ok=True)
s.CACHE=wide.CACHE=C


def single(name):
    path=C/(name+'s0.json')
    if not path.exists():
        s.search(name)
    return [[i,0,c] for i,c in json.loads(path.read_text())]


def mixed():
    nm='2534e';other='2534a';z=wide.make(nm);x=wide.make(other)
    V,a,size=wide.vecs(nm,z);W,_,_=wide.vecs(other,x)
    h=z[4]+[0]*x[1]
    U={2*i+k:V[i]+tuple((1-2*k)*r for r in W[i]) for i in V for k in [0,1]}
    A,t=s.balance(U,h,183)
    sol,y=s.pursuit(A,t,231);js=sorted(i for i in A if i<=231)
    result=s.solve_end(np.array([A[i] for i in js]),y)
    w=s.reduce_end(*result,np.random.default_rng(183))
    sol.update({int(i):int(c) for i,c in zip(js,w) if c})
    s.cert(U,{j:a[j//2] for j in U},nm,h,z[2],size*2,sol)
    return [[i//2,i%2,c] for i,c in sorted(sol.items())]


if __name__=='__main__':
    names=[name for name in TARGETS if name!='2534e']
    with ProcessPoolExecutor(3) as ex:
        rows=dict(zip(names,ex.map(single,names)))
    rows['2534e']=mixed()
    data={name:{'meta':TARGETS[name],'row':r} for name,r in rows.items()}
    (C/'selectors_regenerated.json').write_text(json.dumps(data,sort_keys=True,separators=(',',':'))+'\n')
