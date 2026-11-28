from price_reduce import minimal
from cap_window import states,grid
from pathlib import Path
import sys,json
for n in map(int,sys.argv[1:]):
 P=sorted(minimal(n),key=lambda a:-sum(1<<j for j in a));cells=json.load(open(f'math_research/cells{n}.json'));N=2*n+1;H=1<<(n-1)
 with open(f'math_research/bx{n}.txt','w')as f:
  for v,(j,p,lo,hi)in enumerate(cells):h=P[j];print(v,lo,hi,*[h[(p+i)%N]for i in range(N)],file=f)
 with open(f'math_research/bcap{n}.txt','w')as f:
  for L in [2,3,4]:
   for t in grid(H,L):
    x=states(n,L,t)
    if x is not None and len(x)<=200:
     print(L,t,len(x),file=f)
     for v in x:print(*v,file=f)
