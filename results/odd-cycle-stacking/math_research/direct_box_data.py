"""Standalone, cache-free generation of all input bins/prices and small absorbing-cap tables."""
from pathlib import Path
from price_reduce import minimal
from cap_expand import explore
import sys
def grid(H,L):return [2*H-4,5*H//2-4,3*H-4,7*H//2-4,15*H//4-4,4*H-2]
def build(n,out):
 N=2*n+1;H=1<<(n-1);S=5*H-3;profiles=sorted({tuple(v[p:]+v[:p])for v in minimal(n)for p in range(N)})
 with (out/f'allbun{n}.txt').open('w')as f:
  j=0
  for lo in range((S+N-1)//N,S-H+1,max(1,H//8)):
   hi=min(S-H,lo+max(1,H//8)-1);keep=[]
   for v in profiles:
    w=[1<<k for k in v];W=2*sum(w)-1;assert W>S
    x=[lo]+[0]*(N-1);rem=S-lo
    for i in sorted(range(N),key=w.__getitem__):
     a=min(hi-x[i],rem);x[i]+=a;rem-=a
    if rem==0 and sum(v*t for v,t in zip(x,w))<=W:keep.append(v)
   if keep:print(j,lo,hi,len(keep),*sum((list(v)for v in keep),[]),file=f);j+=1
 with (out/f'bcap{n}.txt').open('w')as f:
  for L in [2,3,4]:
   for t in grid(H,L):
    ls=explore(n,L,t,120,cap=200)
    if not isinstance(ls,list)or len(ls)>200:continue
    print(L,t,len(ls),file=f)
    for v in ls:print(*v,file=f)
 print('n',n,'bins',j,flush=True)
if __name__=='__main__':
 out=Path(sys.argv[1]);out.mkdir(exist_ok=True,parents=True)
 for n in map(int,sys.argv[2:]):build(n,out)
