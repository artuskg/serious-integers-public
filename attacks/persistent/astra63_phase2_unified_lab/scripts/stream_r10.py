"""Supply the R6 authenticated oriented chart from SI_PREFIX. No source changes."""
from pathlib import Path
from hashlib import sha256
import sys,os
def charts():
    db=Path(os.environ['SI_PREFIX'])
    return [db/'r4partial/primes.csv']+[db/f'r6partial/classes_{j+1}_{j+10000000}.csv' for j in range(86000000,1206000000,10000000)]
def stream():
    h=sha256()
    for p in charts():
        raw=p.read_bytes()
        h.update(raw)
        sys.stdout.buffer.write(raw)
    if h.hexdigest()!='97afcc3e052fe2738a5c4e873f5383e07998c941ff53a2045eb0e7e3fe2b9ce3':
        raise ValueError("oriented chart")
if __name__=='__main__':stream()
