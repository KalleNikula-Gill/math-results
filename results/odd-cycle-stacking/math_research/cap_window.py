import geom_linear
from geom_linear import base
from cap_expand import explore,data
from functools import lru_cache
import sys,itertools,os,pickle
old=base.instance
@lru_cache(None)
def states(n,L,t):
 path=f'math_research/capset{n}_{L}_{t}.pkl'
 if os.path.exists(path):
  with open(path,'rb')as f:return pickle.load(f)
 ans=explore(n,L,t,120,cap=80000)
 if not isinstance(ans,list):ans=None
 with open(path,'wb')as f:pickle.dump(ans,f)
 return ans
def grid(H,L):
 return [t for t in [H*2-4,H*5//2-4,H*3-4,H*7//2-4,H*15//4-4,H*4-2]if L<=4 or t>=3*H-4]
@lru_cache(None)
def constraints(n,L,t):
 o=states(n,L,t)
 if o is None:return None
 if not o:return []
 d=2*L
 ww=set()
 for a in range(d):
  for b in range(a,d):
   for k in [0,1,-1]:
    w=tuple(0 if j<a or j>b else 1<<(0 if k==0 else j-a if k==1 else b-j) for j in range(d))
    ww.add(w)
 ww.add(tuple(1<<max(0,min(j,d-1-j)) for j in range(d)))
 # Upper and lower supports for nonnegative weight vector.
 import numpy as np
 A=np.asarray(o,dtype=np.int64);W=np.asarray(sorted(ww),dtype=np.int64);prod=A@W.T
 return [(list(map(int,w)),int(lo),int(hi))for w,lo,hi in zip(W,prod.min(0),prod.max(0))]
def instance(n,h,p,lo,hi,edge=True):
 z=old(n,h,p,lo,hi,edge)
 if z is None:return None
 z=z.rsplit('(check-sat)',1)[0];N=2*n+1;H=1<<(n-1);lo=max(lo,(1<<n)//8+1)
 for L in range(2,min(5,n-1)+1):
  dd=n-L+1;E=[(p+j)%N for j in range(dd,n+L+1)]
  tt=[t for t in grid(H,L)if t<=lo]
  if not tt:continue
  t=max(tt);b=constraints(n,L,t)
  if b is None:continue
  if not b:return '(set-logic QF_LRA)(assert false)(check-sat)'
  for w,lb,ub in b:
   row=[0]*N
   for j,v in zip(E,w):row[j]=v
   x=base.lin(row);z+=f'(assert (<= {x} {ub}))\n'
   if lb:z+=f'(assert (>= {x} {lb}))\n'
  # Small cap sets are imposed exactly by the real LP with finite Boolean OR.
  pos=states(n,L,t)
  if len(pos)<=80:
   z+='(assert (or '+' '.join('(and '+' '.join(f'(= x{i} {a})'for i,a in zip(E,v))+')'for v in pos)+'))\n'
 return z+'(check-sat)\n'
base.instance=instance
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):base.check(n,True)
