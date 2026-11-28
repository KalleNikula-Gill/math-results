from fractions import Fraction as F
def tb(n):
 H=1<<n;res=[]
 for k in range(3):
  f=lambda j:max(1,1<<max(0,j-k))
  t=16 # threshold weight f scaled across p=antipode z
  # use distribution: t*S−sumcost <=P*sum(t-f_i)_+
  B=[(t-f(j))*(1 if not j else 2) for j in range(k+4)if f(j)<t]
  # valid universal lower, n>=13
  lo=(t*(2-F(1,8192))-F(6+3*k,2**k))/sum(B)
  for d in range(15):
   wp=f(d); slack=F(6+3*k,2**k)-2
   hi=min(F(3,2),slack/(wp-1) if wp>1 else 2)
   if hi<lo:continue
   sl=slack-(wp-1)*lo
   # low > S−hi*H >= H*(2-hi)−1
   A=n-d;C=n+d
   best=None
   for l in range(1,A):
    for r in range(1,C):
     B=3*((1<<l)+(1<<r)) # ignore -5; doubles exactly
     if B+4>lo*H:continue
     floor_height=n-k-max(A-l-1,C-r-1)
     if floor_height<1:continue
     U=sl*H/(2**floor_height-1)
     val=5*(U+B)+25
     z=(val/(H*(2-hi)),l,r,B,int(U)+1,float(lo))
     if best is None or z<best:best=z
   res.append((k,d,best))
 return res
if __name__=='__main__':
 for n in range(12,17):
  print('n',n,'worst',max(tb(n),key=lambda z:z[-1][0])); print([(k,d,l,r)for k,d,(v,l,r,*_)in tb(n)])
