# For a fixed middle cap of 2k+1 sites and scale h=H/2^k, search templates.
from functools import lru_cache
from path import prog
from itertools import product
import sys
@lru_cache(None)
def treeclear(x):
 if sum(v*(-1)**i for i,v in enumerate(x))%3==0:return False
 f=prog(x);g=prog(x[::-1])[::-1]
 return any(x[i]+f[i]+g[i+1]>0 for i in range(len(x)))
def plans(k,m,eta,h=64, test=False):
 # h must be 1 mod 3 or -1. eta is actual effective raw charge.
 H=h<<k; L=2*k+1;cap=[(m>>i)&1 for i in range(L)]; s=sum(cap);res=[]
 # affirmative budgets (X,Y) in surrogate purses P=C+#outside etc
 for a in range(3*(1<<k)+2):
  for b in range(3*(1<<k)+2):
   if not(a or b) or ((a-b)*h-eta)%3 or (a+b)*h>=3*H+10:continue
   v=list(cap);v[0]+=a;v[-1]+=b
   if not treeclear(tuple(v)):continue
   # use actual budget thresholds retained separately for cert: if a=0 unserved ordinary cost <=h-2 if s>=1, in the surrogate <=h.
   p=max(a,1)*h;q=max(b,1)*h
   res.append((p+2*q-2,2*p+q-2,'kit',a,b))
 for left in (0,1):
  u=cap[:k+left];v=cap[k+left:][::-1]; arms=[u,v]
  # valuation at 0; cap[0] gives h, moving toward middle doubles.
  Z=[sum((h<<i)*a for i,a in enumerate(z))for z in arms]
  if (eta+Z[0]-Z[1])%3==0:continue
  costs=[]
  for z,w in zip(arms,Z):
   # (3U−2−W) includes furthest. W excludes unserved outside.
   costs.append(3*(h<<max(i for i,a in enumerate(z) if a))-2-w if any(z) else h)
  p,q=costs
  res.append((p+2*q,2*p+q,'gath',left))
 return res
def check(k,m,eta,h=64,bonus=1/3):
 H=h<<k;s=m.bit_count();q=plans(k,m,eta,h);n=2*k+1;T=3*H-2-s
 if not q:return (eta,0,T)
 # scan minimum Q given P, verify for exact h; transfer to parametric later.
 for P in range(T+1):
  Q=max(0,(3*(T-P)-P+2)//3,(3*(T-P)+3)//4) if bonus else max(0,T-P)
  if not any(P+2*Q>=x and 2*P+Q>=y for x,y,*z in q):return (eta,P,Q)
 return None
if __name__=='__main__':
 k=int(sys.argv[1]);h=int(sys.argv[2])if len(sys.argv)>2 else 64;b=int(sys.argv[3])if len(sys.argv)>3 else 1
 fails=[];N=2*k+1
 for m in range(1<<N):
  if m>int(f'{m:0{N}b}'[::-1],2):continue
  for eta in range(3):
   r=check(k,m,eta,h,b)
   if r:fails.append((f'{m:0{N}b}',r))
 print(k,h,b,len(fails),fails[:120],flush=True)
