import geom_linear
from geom_linear import base
from smtcheck import query
from price_reduce import minimal
import time,json,sys
def scan(n):
 N=2*n+1;H=1<<(n-1);S=5*H-3;ph=sorted(minimal(n),key=lambda a:-sum(1<<j for j in a));start=time.monotonic();sat=[];counts=[0,0,0]
 for j,h in enumerate(ph):
  for p in sorted(range(N),key=lambda i:h[i]):
   todo=[(max(S//N,(1<<n)//8+1),S-H)]
   while todo:
    lo,hi=todo.pop();z=base.instance(n,h,p,lo,hi);counts[0]+=1
    if z is None:continue
    result=query(z).strip()
    if result=='unsat':counts[1]+=1;continue
    if result!='sat':raise RuntimeError(result)
    if hi-lo<max(1,H//8):sat.append([j,p,lo,hi]);counts[2]+=1;continue
    m=(lo+hi)//2;todo.extend([(lo,m),(m+1,hi)])
  if j%5==4:print(n,j,counts,round(time.monotonic()-start,1),flush=True)
 print('TOTAL',n,counts,cells_file(n),flush=True);open(cells_file(n),'w').write(json.dumps(sat))
def cells_file(n):return f'math_research/cells{n}.json'
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):scan(n)
