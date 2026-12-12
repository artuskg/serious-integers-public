"""Read the frozen 60,741,361-prime ledger and add a ten-trace moment channel."""
from pathlib import Path
from hashlib import sha256
import subprocess,json
from ledger_r6 import paths,seal,C
from verify_r3 import ck,sha,load

ROOT=Path(__file__).resolve().parents[1]
PART=ROOT/'partial'
CUT=1206000000
def chart(rebuild=False):
    PART.mkdir(exist_ok=True)
    x=load('cusp_r6.json')['ledger']
    ck(x[:3]==seal(CUT),'prime signature')
    y=C/('cells%d.txt'%CUT)
    ck(sha(y)==x[3],'earlier cells')
    src=ROOT/'scripts/gcells_r9.cc'
    key='g9-'+sha(src)[:14]
    z=PART/(key+'.txt')
    if rebuild or not z.exists():
        exe=PART/key
        subprocess.run(['g++','-std=c++17','-O3',str(src),'-lgmpxx','-lgmp','-o',str(exe)],check=True)
        with subprocess.Popen([str(exe)],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as proc:
            # The output contains many integers. Stream both ends concurrently.
            import threading
            def feed():
                for f in paths(CUT):
                    with f.open('rb') as fd:
                        for b in iter(lambda:fd.read(1<<20),b''):proc.stdin.write(b)
                proc.stdin.close()
            t=threading.Thread(target=feed);t.start()
            raw=proc.stdout.read();t.join();ck(proc.wait()==0,'moments')
        z.write_bytes(raw)
    return y,z,[*x,sha(src),sha(z)]
if __name__=='__main__':print(chart()[-1])
