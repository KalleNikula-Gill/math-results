from fractions import Fraction as F
def tb(n,base):
 H=1<<n;res=[]
 for k in range(3):
  f=lambda j:1<<max(0,j-k)
  C=F(8+3*k,2**k);t=16
  # 2 antipodes each at every level 0,...,n-1 (1 only at peak, where f>=16)
  C0=sum(2*(t-f(j)) for j in range(k+4))
  lo=(t*(3-F(2,2**base))-C)/C0
  # c*f <= C*H-7 => sum(f-1)c <= (C-3)*H-5.
  sl=C-3
  for d in range(n+1):
   wp=f(d)
   hi=min(F(11,4),sl/(wp-1)if wp>1 else 3)
   if hi<lo:continue
   slack=sl-(wp-1)*lo;A=n-d;C1=n+1+d
   best=None
   for l in range(1,A):
    for r in range(1,C1):
     B=3*((1<<l)+(1<<r))
     if B+4>lo*H:continue
     m=n-k-max(A-l-1,C1-r-1)
     if m<1:continue
     U=slack*H/((1<<m)-1)
     val=5*(B+U)+25
     z=val/(H*(3-hi)),l,r,lo
     if best is None or z<best:best=z
   res.append((k,d,best))
 return res
if __name__=='__main__':
 for n in [16,17]:
  t=tb(n,13)
  assert all(z[2] and z[2][0]<1 for z in t)
  for k in range(3):
   lo=next(z[2][3] for z in t if z[0]==k)
   assert (F(8+3*k,2**k)-3)/(2**(n-k)-1)<lo
  print(n,'cases',len(t),'worst exact ratio',max(z[2][0] for z in t))
