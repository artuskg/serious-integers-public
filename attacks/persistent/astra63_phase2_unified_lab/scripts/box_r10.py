"""All integral sign-column lifts at height <= 2. Exact LDL data, bounded C++."""
from pathlib import Path
import subprocess
from hashlib import sha256
from math import isqrt
import json
from frame_r10 import M,diag,ck,zz,base

ROOT=Path(__file__).resolve().parents[1]
S=2**19
D=2**8


def payload(A,T,K):
    # Because the word image is saturated, a full rank kernel with the
    # complementary Gram determinant is the entire integral kernel.
    R,N=47,66
    B=M(K)
    ck(B.nrows()==R and B.ncols()==N and zz(B).rank()==R,'kernel basis')
    ck(A*B.transpose()==M(19,R) and (B*B.transpose()).det()==(A*A.transpose()).det(),
       'full integral kernel')
    def par(u):
        return [int(v)%2 for v in u]
    ck(any(par(T.entries())) and par(T.entries()) not in list(map(par,A.transpose().tolist())),
       'at least two odd coordinates')
    C=M(K+[[1]*N])
    G=C*C.transpose()
    bounds=[isqrt(258*int(t.p)//int(t.q)) for t in diag(G.inv())[:-1]]
    for i in range(R+1):
        ck(G[i,i]>0,'positive pivot')
        for j in range(i+1,R+1):
            for h in range(j,R+1):
                G[j,h]-=G[i,j]*G[i,h]/G[i,i]
    def floor(t):
        return int(t.p)//int(t.q)
    A0=[floor(D*t) for t in diag(G)]
    U=[[floor(S*G[i,j]/G[i,i]) if j>i else 0 for j in range(R+1)] for i in range(R)]
    errors=[1+sum(bounds[i+1:]) for i in range(R)]
    ck(min(A0)>258*D//64 and max(A0)<2**16,'cost range')
    ck(all(0<b<100 for b in bounds) and max(errors)<S,'bound range')
    ck(max(sum(abs(t)*b for t,b in zip(v,bounds+[1])) for v in U)<2**28,'center range')
    ck(max(sum(abs(K[i][j])*bounds[i] for i in range(R)) for j in range(N))<2**25,'leaf range')
    rows=K+U+[A0,bounds,errors]
    return ('\n'.join(' '.join(map(str,r)) for r in rows)+'\n').encode(),bounds[-1]


def run(sector,K,work=None,resume=False):
    g,v,A,u,T,tail=base(sector)
    block,b=payload(A,T,K)
    src=ROOT/'scripts/box_r10.cc'
    seal=sha256(src.read_bytes()+block).hexdigest()
    work=work or ROOT/'partial'
    work.mkdir(parents=True,exist_ok=True)
    exe=work/('box10-'+seal[:16])
    subprocess.run(['g++','-pipe','-O3','-std=c++17',str(src),'-o',str(exe)],check=True)
    hits,steps=[],[]
    for j in range(-b,b+1):
        path=work/(exe.name+'_'+str(j)+'.txt')
        text=path.read_text() if resume and path.exists() else ''
        if not text or not text.splitlines()[-1].startswith('done '):
            text=subprocess.check_output([str(exe)],input=block+(str(j)+'\n').encode()).decode()
            path.write_text(text)
        lines=text.splitlines()
        words=lines[-1].split()
        ck(len(words)==51 and words[0]=='done' and int(words[1])==j and int(words[2])==len(lines)-1,
           'whole slice')
        steps.append(list(map(int,words[1:])))
        for row in lines[:-1]:
            t,*v=row.split()
            y=list(map(int,v))
            ck(t=='hit' and len(y)==66 and max(map(abs,y))<=2 and A*M([y]).transpose()==T,
               'lifted word')
            hits.append(y)
        print('box',j,'nodes',sum(steps[-1][2:]),'hits',len(lines)-1,flush=True)
    ck(len(hits)==len(set(map(tuple,hits))) and [1]*66 in hits,'enumeration')
    return dict(kernel=K,seal=seal,steps=steps,lifts=sorted(hits))


if __name__=='__main__':
    data=json.loads((ROOT/'sector_r10.json').read_text())
    K=json.loads((ROOT/'box_r10.json').read_text())['kernel']
    obj=run(data,K,ROOT/'partial',resume=True)
    print('total nodes',sum(sum(x[2:]) for x in obj['steps']),'lifts',len(obj['lifts']))
    (ROOT/'box_r10.json').write_text(json.dumps(obj,separators=(',',':'))+'\n')
