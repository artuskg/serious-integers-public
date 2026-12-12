"""Checkpoint the disjoint prime intervals. A cache is keyed by the source hash."""
from hashlib import sha256
from pathlib import Path
from subprocess import check_call, check_output
import json

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT/'scripts/lifts_r8.cc'
PART = ROOT/'partial'
def generate(fresh=False):
    PART.mkdir(exist_ok=True)
    key = sha256(SRC.read_bytes()).hexdigest()
    exe = PART/('lift8-'+key[:16])
    check_call(['g++','-O3','-std=c++17',str(SRC),'-o',str(exe)])
    step = 100_000_000
    chunks, pairs = [], []
    for a in range(0,4_200_000_000,step):
        b = a+step
        f = PART/(exe.name+'-'+str(a)+'.txt')
        if fresh or not f.exists():
            raw = check_output([str(exe),str(a),str(b)],text=True)
            f.write_text(raw)
        rows = [list(map(int,s.split())) for s in f.read_text().splitlines()]
        if rows[-1][:3]!=[0,a,b] or rows[-1][-2:]!=[len(rows)-1,sum(r&1 for p,r in rows[:-1])]:
            raise ValueError(f.name)
        chunks.append(rows[-1][1:])
        pairs.extend(rows[:-1])
    return dict(source=key,segments=chunks,lifts=sorted(pairs),
                totals=[sum(r[j] for r in chunks) for j in range(2,6)])
if __name__=='__main__':
    out=generate()
    print(out['totals'],out['lifts'])
    (ROOT/'segments_r8.json').write_text(json.dumps(out,indent=1)+'\n')
