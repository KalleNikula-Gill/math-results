import sys
from functools import lru_cache
from price_profiles import arm,canon
@lru_cache(None)
def prof(n):
 S=3*(1<<n)-2;out=set()
 for k in range(3):
  for bl in range(k+1):
   for fl in [0,1]:
    for a in arm(n-k,bl,fl):
     for b in arm(n-k,k-bl,1-fl):
      x=a+b[-2:0:-1]
      if 2*sum(1<<i for i in x)>S:out.add(canon(x))
 print(n,'initial profiles',len(out),flush=True);return sorted(out)
def compact(n):
 # Domination across dihedral height profiles, compare affine normalized weights with cutoff W−S. One orientation suffices for a test; price-reduction.
 import numpy as np
 S=3*(1<<n)-2;V=prof(n);red=[]
 for v in sorted(V,key=lambda x: (sum((1<<h)-1 for h in x)/(2*sum(1<<h for h in x)-1-S)) if 2*sum(1<<h for h in x)>S+1 else 1e20):
  N=len(v);w=np.array([(1<<h)-1 for h in v],dtype=np.int64);D=2*sum(1<<h for h in v)-S-1
  if any(np.any(np.all(ww*D<=w*dd,axis=1)) for dd,ww,o in red):continue
  W=np.array([[(1<<h)-1 for h in y[i:]+y[:i]] for y in (v,v[::-1]) for i in range(N)],dtype=np.int64)
  red.append((D,W,v))
 print(n,'minimal profiles',len(red),flush=True);return [v for _,__,v in red]
def run(n):
 S=3*(1<<n)-2;N=2*n+1;H=1<<n;V=compact(n)
 with open(f'clf{n}.txt','w')as f:
  j=0
  for v in V:
   W=2*sum(1<<s for s in v)-1
   for y in sorted({v[i:]+v[:i]for i in range(N)}):
    w=[1<<q for q in y]
    # reflection about pivot unnecessary as permitted bounds symmetric
    for lo in range((S+N-1)//N,11*H//4,max(1,H//8)):
     hi=min(lo+H//8-1,11*H//4-1)
     x=[lo]+[0]*(N-1);rem=S-lo
     for i in sorted(range(N),key=w.__getitem__):
      z=min(hi-x[i],rem);x[i]+=z;rem-=z
     if rem==0 and sum(s*t for s,t in zip(w,x))<=W:
      print(j,lo,hi,1,W,*y,file=f);j+=1
 print(n,'cells',j,flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):run(n)
