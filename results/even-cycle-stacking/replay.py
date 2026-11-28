"""Offline end-to-end replay; 'OK' is accepted only after checking every bin and zero unresolved leaves."""
from pathlib import Path
import argparse,subprocess,hashlib,os
from even_induct import tb
from even_data import run
def call(argv):
    return subprocess.run(argv, check=True, text=True, capture_output=True).stdout
def main():
    p=argparse.ArgumentParser();p.add_argument('--skip-retrograde',action='store_true');args=p.parse_args()
    os.chdir(Path(__file__).resolve().parent)
    def compile(src,out):call(['g++','-std=c++17','-O3','-fsanitize=undefined','-fno-sanitize-recover=all',src,'-o',out])
    if not args.skip_retrograde:
        compile('even_losers.cpp','even_losers')
        for n in range(2,7):
            log=call(['./even_losers',str(2*n)]);Path(f'retro{n}.log').write_text(log)
            last=log.strip().splitlines()[-1]; assert last==f'{(2<<n)-1} 0',last
            print('retrograde OK:',n,last,flush=True)
    for n in [14,15]:
        rows=tb(n); assert len(rows)==14 and all(v[0]<1 for k,d,v in rows)
        print('cutoff OK:',n,'worst',max(v[0]for k,d,v in rows),flush=True)
    compile('even_box.cpp','even_box')
    for n in range(7,14):
        run(n)
        ids=[int(l.split()[0])for l in Path(f'evp{n}.txt').read_text().splitlines()]
        assert ids==list(range(19))
        log=call(['./even_box',str(n),f'evp{n}.txt',f'evcap{n}.txt']);Path(f'box{n}.log').write_text(log)
        rows=[l.split()for l in log.splitlines()]
        assert [int(z[0])for z in rows]==ids and all(z[1]=='OK' and z[-2:]==['exact','0']for z in rows)
        print('box OK:',n,len(rows),sum(int(z[3])for z in rows),flush=True)
if __name__=='__main__':main()
