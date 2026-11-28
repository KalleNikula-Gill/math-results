from cap_thresholds import mask_bound
from functools import lru_cache
from itertools import product
@lru_cache(None)
def data(n,L):
 out=[0]*(1<<(2*L));R=n-L
 for x in range(1<<n):
  left=(x>>R)
  for y in range(1<<n):
   # cap order positive arm near to far, then negative arm far to near
   rev=int(f'{y>>R:0{L}b}'[::-1],2)
   i=left+(rev<<L);out[i]=max(out[i],mask_bound(n,x,y))
 return out
def explore(n,L,t,limit=100,cap=10000000):
 D=2*L;f=[set()for _ in range(D+1)]
 for i,cost in enumerate(data(n,L)):
  if cost>t:
   v=tuple(i>>j&1 for j in range(D));f[sum(v)].add(v)
 cur=set();pre=set();out=[]
 for mass in range(limit+1):
  good=set() if mass>D else f[mass].copy()
  cands=set()
  for y in cur:
   for v in range(D):
    if y[v]:
     for u in [v-1,v+1]:
      if 0<=u<D:
       x=list(y);x[v]-=1;x[u]+=2;cands.add(tuple(x))
  for y in pre:
   for u in [0,D-1]:
    x=list(y);x[u]+=2;cands.add(tuple(x))
  for x in cands:
   keep=True
   for u in range(D):
    if x[u]>=2:
     for v in [u-1,u+1]:
      y=list(x);y[u]-=2
      if 0<=v<D:y[v]+=1;s=cur
      else:s=pre
      if tuple(y)not in s:
       keep=False;break
     if not keep:break
   if keep:good.add(x)
  out+=sorted(good);pre,cur=cur,good
  if mass>D and not pre and not cur:return out
  if len(out)>cap:return ('large',mass,len(out))
 return ('unfinished',mass,len(out))
if __name__=='__main__':
 for n in [7]:
  H=1<<(n-1)
  for L in [2,3,4,5,6,7]:
   for t in [4*H-8,7*H//2,3*H,5*H//2,2*H]:
    o=explore(n,L,t,100,cap=400000);print(n,L,t,(len(o),max(map(sum,o)))if isinstance(o,list)and o else o,flush=True)
