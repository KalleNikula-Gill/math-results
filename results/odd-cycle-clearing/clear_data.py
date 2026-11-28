from clear_adj import treeclear
from functools import lru_cache
from itertools import product
import sys
@lru_cache(None)
def data(n,L):
 D=2*L;H=1<<n;h=H>>(L-1)
 out=[]
 for m in range(1<<D):
  v=[m>>i&1 for i in range(D)];th=[10*H]*3
  arms=[v[:L],v[L:][::-1]];Z=[sum((h<<i)*a for i,a in enumerate(z))for z in arms]
  # 3U-2-W for filled arm, conservative h term if no cap tokens on arm.
  gather=sum(3*(h<<max(i for i,a in enumerate(z)if a))-2-w if any(z)else h-2 for z,w in zip(arms,Z))
  for eta in range(3):
   if (eta+sum(Z))%3:th[eta]=max(1,gather)
  for a in range(1+(3<<L-1)):
   for b in range(1+(3<<L-1)-a):
    if not(a or b):continue
    w=v.copy();w[0]+=a;w[-1]+=b
    if not treeclear(tuple(w)):continue
    e=(a+b)*h%3
    c=(a+b)*h+(max(0,h-3)if not(a and b)else 0)
    th[e]=min(th[e],max(1,c-2))
  out.append(max(th))
 return out
def explore(n,L,t,limit=1200):
 D=2*L;f=[set()for _ in range(D+1)]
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
  if len(out)>limit:return None
def run(n):
 N=2*n+1;H=1<<n;S=3*H-2
 with open(f'clcap{n}.txt','w')as f:
  for L in [1,2,3,4]:
   if L>=n:continue
   for t in sorted({j*H//16-2 for j in range(6,49,2)}|{11*H//4}):
    st=explore(n,L,t)
    if st is not None:
     print(L,t,len(st),file=f)
     for x in st:print(*x,file=f)
 print(n,"cap data generated",flush=True)
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):run(n)
