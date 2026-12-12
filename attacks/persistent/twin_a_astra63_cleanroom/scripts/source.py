"""Pinned read-only in-memory source viewer. No extraction or Lean calls."""
import io,tarfile,hashlib,re,sys
from pathlib import Path
root=Path(__file__).absolute().parents[1]
f=root.parent.parent/'wave-15r'/'statements_only.tar'
b=f.read_bytes(); sha=hashlib.sha256(b).hexdigest()
assert len(b)==346624 and sha=='fc095790bfb419eed8ba2c9802dffa07d5c4a53b69b90827090fd90c4ef594a8'
with tarfile.open(fileobj=io.BytesIO(b)) as t:
    files={m.name[16:-5]:t.extractfile(m).read().decode().splitlines() for m in t if m.isfile() and m.name.startswith('statements_only/') and m.name.endswith('.lean')}
assert len(files)==41
if __name__=='__main__':
    print(len(b),sha,len(files))
    args=sys.argv[1:]
    if not args:
        for name,ls in sorted(files.items()):
            decls=[str(i)+':'+s.strip()[:86] for i,s in enumerate(ls,1) if re.search(r'\b(?:theorem|axiom|conjecture)\s+\w',s) and not s.startswith(('--',' '))]
            print(name,len(ls),'; '.join(decls[-5:]))
        for word in ('Goldbach','TwinPrimes','PrimeGaps'):
            print(word,[n for n,ls in files.items() if word.lower() in '\n'.join(ls).lower()])
    for arg in args:
        n,_,ran=arg.partition(':'); ls=files[n]; print('###',n)
        lo,hi=map(int,ran.split('-')) if ran else (1,len(ls))
        for i in range(lo,min(len(ls),hi)+1): print(str(i),ls[i-1])
