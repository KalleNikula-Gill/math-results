"""Run in this directory. Regenerates data and independently checks every exit/log result."""
from pathlib import Path
import subprocess,sys,os
from concurrent.futures import ThreadPoolExecutor
os.environ['OPENBLAS_NUM_THREADS']='1'
def run(c):return subprocess.check_output(c,text=True)
def cpp(f):subprocess.run(['g++','-std=c++17','-O3',f+'.cpp','-o','./'+f],check=True)
print(run([sys.executable,'clear_adj_cert.py']),end='');print(run([sys.executable,'clear_cutoff.py']),end='')
cpp('clear_losers')
for n in range(1,6):
 lines=run(['./clear_losers',str(2*n+1)]).splitlines()
 assert list(map(int,lines[-1].split()))==[3*(1<<n)-2,0]
 print('small n',n,'last layer',lines[-1])
cpp('clear_box')
def verify(n):
 expected=[818,863,904,947,995,1043,1139,1190,1223,1259][n-6]
 run([sys.executable,'clear_data.py',str(n)]);run([sys.executable,'clear_focus.py',str(n)])
 cells=Path(f'clf{n}.txt').read_text().splitlines();assert len(cells)==expected
 logs=run(['./clear_box',str(n),f'clf{n}.txt',f'clcap{n}.txt']).splitlines()
 assert len(logs)==len(cells) and all(row.split()[:2]==[str(i),'OK'] for i,row in enumerate(logs))
 return n,len(logs),sum(int(row.split()[3])for row in logs)
with ThreadPoolExecutor(int(os.getenv('CLEAR_JOBS','2')))as ex:
 for n,c,b in ex.map(verify,range(6,16)):print('finite n',n,'cells',c,'boxes',b,flush=True)
print('All positive integers n covered.')
