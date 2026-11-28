from itertools import combinations
from functools import lru_cache
def arm(D,back,flat):
 out=[]
 L=D+2*back+flat
 for bs in combinations(range(L),back):
  for f in (range(L)if flat else [-1]):
   if f in bs:continue
   cur=0;r=[0]
   for i in range(L):
    cur+= -1 if i in bs else 0 if i==f else 1
    if cur<0 or cur>D:break
    r.append(cur)
   if len(r)==L+1:out.append(tuple(r))
 return out
def canon(x):
 n=len(x);lo=min(x)
 return min(z[i:]+z[:i]for z in [x,x[::-1]]for i in range(n)if z[i]==lo)
def profiles(n):
 s=5*(1<<(n-1))-3;out=set()
 for k in range(3):
  d=n-k
  for bl in range(k+1):
   for fl in [0,1]:
    for a in arm(d,bl,fl):
     for b in arm(d,k-bl,1-fl):
      x=a+b[-2:0:-1]
      if (sum(1<<i for i in x)*2>s):out.add(canon(x))
 return sorted(out)
if __name__=='__main__':
 for n in range(5,21):
  x=profiles(n);print(n,len(x),[(n-d,sum(max(a)==d for a in x))for d in range(n,n-3,-1)],flush=True)
