from fractions import Fraction as F
from functools import cache
@cache
def clears(x):
 if sum(x)==1: return True
 return any(clears(tuple(v-2*(k==i)+(k==j) for k,v in enumerate(x)))
            for i,vi in enumerate(x) if vi>=2 for j in (i-1,i+1) if 0<=j<3)
def plans(h,m,e):
 cap=[(m>>i)&1 for i in range(3)]; r=[]
 for a in range(7):
  for b in range(7-a):
   if 1<=a+b and ((a-b)*h-e)%3==0 and clears((cap[0]+a,cap[1],cap[2]+b)):
    p,q=max(1,a)*h,max(1,b)*h
    r.append((p+2*q-2,2*p+q-2))
 for l in range(2):
  arms=[cap[:1+l],cap[1+l:][::-1]]
  w=[sum((h<<i)*a for i,a in enumerate(z)) for z in arms]
  if (e+w[0]-w[1])%3==0: continue
  p,q=[3*(h<<max(i for i,a in enumerate(z) if a))-2-v if any(z) else h for z,v in zip(arms,w)]
  r.append((p+2*q,2*p+q))
 return r
def ceilr(x,r): return -((-F(x)+r)//3)*3+r
def floorr(x,r): return ((F(x)-r)//3)*3+r
def windows(h,m,e):
 T=6*h-2-m.bit_count()
 P=plans(h,m,e); xs=[0]+sorted(set(a for a,b in P))+[None]
 for i,(lo,un) in enumerate(zip(xs,xs[1:])):
  Y=min((b-1 for a,b in P if a<=lo),default=None)
  for r in range(3):
   low=[lo,T]
   high=[un-1] if un is not None else []
   if Y is not None:
    y=floorr(Y,-r)
    low += [F(9*T-5*y,2),F(9*T-2*y,5)]
    high += [2*y]
   yield i,r, [ceilr(x,r) for x in low],[floorr(x,r) for x in high]
for h in range(4,124):
 if h%3==0:continue
 for m in range(8):
  for e in range(3):
   for i,r,L,U in windows(h,m,e):
    assert U and max(L)>min(U),(h,m,e,i,r,L,U)
for mod30 in range(30):
 if mod30%3==0: continue
 h=120+mod30
 for m in range(8):
  for e in range(3):
   P=plans(h,m,e); Q=plans(h+30,m,e)
   assert len(P)==len(Q)
   # Every individual ordering comparison in threshold values remains in the same weak order.
   for a in (0,1):
    for i in range(len(P)):
     for j in range(len(P)):
      v=P[i][a]-P[j][a];w=Q[i][a]-Q[j][a]
      assert v==w==0 or v*(w-v)>=0 and v!=0
   W=list(windows(h,m,e)); X=list(windows(h+30,m,e)); assert len(W)==len(X)
   for (i,r,L,U),(j,s,LL,UU) in zip(W,X):
    assert (i,r)==(j,s) and len(L)==len(LL) and len(U)==len(UU)
    assert any(a>b and aa-a>=bb-b for a,aa in zip(L,LL) for b,bb in zip(U,UU)),(h,m,e,i,r,L,U,LL,UU)
print("Verified exact-one odd clearing adjacent theorem, 48 cap/charge/scale-residue cases, via independent direct three-vertex reachability and exact affine congruence windows.")
