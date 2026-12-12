#!/usr/bin/env python3
"""Optional reproducible proposal search; not part of the exact matrix replay."""
import json,sys
import wide,select_r2 as s
from verify_r3 import gp,ROOT

C=ROOT/'r4partial'; C.mkdir(exist_ok=True)
s.CACHE=wide.CACHE=C
wide.gp=gp
if __name__=='__main__':
    for nm in sys.argv[1:] or ['4290u','3990g']:
        z=wide.make(nm)
        print(nm,z[:3],len(z[3]),flush=True)
        if not (C/(nm+'s0.json')).exists(): s.search(nm)
        print(json.loads((C/(nm+'s0.json')).read_text()),flush=True)
