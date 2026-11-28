from price_profiles import arm,canon
from functools import lru_cache
from itertools import product
from pathlib import Path
import sys
def prof(n):
 N=2*n;S=(2<<n)-1;out=set()
 for k in range(3):
  for bl in range(k+1):
   for a in arm(n-k,bl,0):
    for b in arm(n-k,k-bl,0):
     x=a+b[-2:0:-1]
     if sum(1<<j for j in x)*2>S:out.add(canon(x))
 return sorted(out)
def threshold(n,L,M,R): # L,R represented by sum weights 2^depth
 H=1<<n;u=1<<(L.bit_length()-1)if L else 0;v=1<<(R.bit_length()-1)if R else 0
 if not M:return max(1,(3*u-2-L if u else 0)+(3*v-2-R if v else 0))
 cost=2*H-2-L-R
 for s,t in [(L,R),(R,L)]:
  if s<H//2:continue
  extras=s-H//2+t
  adj=lambda z:3*((1<<(z.bit_length()-1))-1)if z else 0
  cost=min(cost,max(H//2+adj(t),H+adj(s-H//2),3*H//2)-extras-2)
 return max(1,cost)
@lru_cache(None)
def data(n,L):
 D=2*L+1;d=n-L
 out=[];opts=[0]+[1<<i for i in range(1,d)]
 for y in range(1<<D):
  a=sum(1<<(d+j) for j in range(L) if (y>>j)&1);b=sum(1<<(d+j) for j in range(L)if y>>(2*L-j)&1)
  out.append(max(threshold(n,a+x,(y>>L)&1,b+z)for x in opts for z in opts))
 return out
def explore(n,L,t,cap=1200):
 D=2*L+1;f=[set()for _ in range(D+1)]
 for i,th in enumerate(data(n,L)):
  if th>t:
   v=tuple(i>>j&1 for j in range(D));f[sum(v)].add(v)
 pre=set();cur=set();out=[]
 for m in range(100):
  good=set()if m>D else f[m].copy();cand=set()
  for y in cur:
   for i,s in enumerate(y):
    if s:
     for j in [i-1,i+1]:
      if 0<=j<D:
       x=list(y);x[i]-=1;x[j]+=2;cand.add(tuple(x))
  for y in pre:
   for i in (0,D-1):
    x=list(y);x[i]+=2;cand.add(tuple(x))
  for x in cand:
   okay=True
   for i,s in enumerate(x):
    if s<2:continue
    for j in [i-1,i+1]:
     y=list(x);y[i]-=2
     if 0<=j<D:y[j]+=1;ok=tuple(y)in cur
     else:ok=tuple(y)in pre
     if not ok:okay=False;break
    if not okay:break
   if okay:good.add(x)
  out+=sorted(good);pre,cur=cur,good
  if m>D and not pre and not cur:return out
  if len(out)>cap:return None
def run(n):
 N=2*n;H=1<<n;S=2*H-1
 V=sorted({v[i:]+v[:i] for x in prof(n) for v in [x,x[::-1]] for i in range(N)})
 with open(f'evp{n}.txt','w')as f:
  j=0
  for lo in range((S+N-1)//N,3*H//2-2,max(1,H//16)):
   hi=min(lo+H//16-1,3*H//2-3);keep=[]
   for v in V:
    w=[1<<s for s in v];x=[lo]+[0]*(N-1);rem=S-lo
    for i in sorted(range(N),key=w.__getitem__):
     z=min(hi-x[i],rem);x[i]+=z;rem-=z
    if rem==0 and sum(s*t for s,t in zip(w,x))<2*sum(w):keep.append(v)
   if keep:print(j,lo,hi,len(keep),*(a for v in keep for a in v),file=f);j+=1
 with open(f'evcap{n}.txt','w')as f:
  for L in [1,2,3,4]:
   for t in sorted({j*H//16-2 for j in range(8,25,2)}):
    st=explore(n,L,t)
    if st is not None:
     print(L,t,len(st),file=f)
     for x in st:print(*x,file=f)
 print(n,j,len(V),flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):run(n)
