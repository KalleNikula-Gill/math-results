from functools import lru_cache
def mask_bound(n,L,R):
 # L,R are bitmasks at depths 1,...,n. Sufficient root threshold for all p>=bound.
 if not L and not R:return 1
 if L.bit_length()<R.bit_length():L,R=R,L
 d=L.bit_length();e=R.bit_length();U=1<<d;V=1<<e
 Wl=2*L-U;Wr=(2*R-V if R else 0);W=Wl+Wr
 if not R:return 2*U-2-Wl
 root=2*(U+V)-4-W
 if d!=n:return root
 H=1<<(n-1);k=n-e
 if k:
  arr=[2*H+2*V-3-W,3*H+2*V-3-W,4*H-V-W]
  # k=1 these are 4H−3,5H−3,3H.
 else:
  q1=4*H-W
  j=(R^(1<<(n-1))).bit_length()
  j2=(L^(1<<(n-1))).bit_length()
  q2=2*H-W+3*((1<<min(j,j2))-1) # reflect for cheaper recovery
  q3=3*H-W if min(Wl,Wr)<=H else 6*H-3-W
  arr=[q1,q2,q3]
 return min(root,max(arr)-2)
@lru_cache(None)
def caps(n):
 ans=[-1]*16
 for L in range(1<<n):
  for R in range(1<<n):
   # E=(L near,L far,R far,R near)
   Y=((L>>(n-2)&1)<<0)|((L>>(n-1)&1)<<1)|((R>>(n-1)&1)<<2)|((R>>(n-2)&1)<<3)
   ans[Y]=max(ans[Y],mask_bound(n,L,R))
 return ans
if __name__=='__main__':
 for n in range(6,10):print(n,caps(n))
@lru_cache(None)
def possible_caps(n,threshold,limit=100):
 tab=caps(n);layers=[set(),set()];out=[]
 for m in range(limit):
  cur=set()
  for a in range(m+1):
   for b in range(m+1-a):
    for c in range(m+1-a-b):
     x=(a,b,c,m-a-b-c)
     if max(x)<=1:
      if tab[sum(u<<i for i,u in enumerate(x))]>threshold:cur.add(x)
      continue
     g=True
     for i in range(4):
      if x[i]<2:continue
      for j in (i-1,i+1):
       y=list(x);y[i]-=2
       if 0<=j<4:y[j]+=1;prev=layers[-1]
       else:prev=layers[-2]
       if tuple(y)not in prev:g=False;break
      if not g:break
     if g:cur.add(x)
  layers.append(cur);out.extend(cur)
  if m>4 and not cur and not layers[-2]:return tuple(sorted(out))
 raise ValueError('cap exploration not closed',n,threshold,limit)
