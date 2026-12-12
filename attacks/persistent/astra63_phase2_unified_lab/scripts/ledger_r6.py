"""Extend the frozen 41959 oriented prefix. Resume complete charts, never append partial bytes."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from verify_r3 import ROOT,ck,sha
import ray_r4 as old
C=ROOT/'r6partial'
C.mkdir(exist_ok=True)
STEP=10_000_000
START=old.CUT

def charts(cut,workers=2):
    ck(START<cut<1_760_000_000 and (cut-START)%STEP==0,'cut')
    before=old.CACHE
    full=before/'primes.csv'
    if not full.exists():full=old.ledger()
    ck(sha(full)==old.ALL,'prefix')
    old.CACHE=C
    try:
        overlap=old.shard((85_000_001,START))
        ck(full.read_bytes().endswith(overlap.read_bytes()) and overlap.stat().st_size>100000,'chart transition')
        with ThreadPoolExecutor(max_workers=workers) as pool:
            for path in pool.map(old.shard,[(i+1,i+STEP) for i in range(START,cut,STEP)]):
                print(path.name,sha(path),flush=True)
    finally:old.CACHE=before

def paths(cut):
    return [old.CACHE/'primes.csv']+[C/('classes_%d_%d.csv'%(i+1,i+STEP)) for i in range(START,cut,STEP)]

def seal(cut):
    digest=sha256();count=0
    for f in paths(cut):
        data=f.read_bytes();digest.update(data);count+=data.count(b'\n')
        if f.name=='primes.csv':ck(digest.hexdigest()==old.ALL,'overlap')
    return [cut,count,digest.hexdigest()]

if __name__=='__main__':
    import sys
    n=int(sys.argv[1])
    charts(n);print(seal(n))
