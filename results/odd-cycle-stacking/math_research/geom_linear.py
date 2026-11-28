import profile_cert as base
import math,sys
old=base.instance
def instance(n,h,p,lo,hi,edge=True):
 z=old(n,h,p,lo,hi,edge)
 if z is None:return None
 z=z.rsplit('(check-sat)',1)[0]
 N=2*n+1;H=1<<(n-1);S=5*H-3
 lo=max((1<<n)//8+1,lo)
 # Valid integer tangent product bounds for all p-affordable I.
 for l in range(n+1):
  for r in range(n+1):
   m=l+r+1
   if m<2 or m>=N:continue
   ix=[(p+i)%N for i in range(-l,r+1)]
   # Exact reserve delivered 1 at two endpoints, 2 all interior, 1 extra.
   B=1+sum((1 if j in(0,m-1)else 2)*(1<<abs(j-l))for j in range(m))
   if B+4>lo:continue
   D=1<<max(l,r);A=[1]*N
   for i in ix:A[i]=0
   R=[-2*S*D*v for v in A]
   for j,i in enumerate(ix):
    d=abs(j-l);R[i]+=(lo-B)*((D<<d)+(D>>d)-2*D)
   b=D*(2*S*(B+5)+25)
   z+=f'(assert (<= {base.lin(R)} {b}))\n'
 return z+'(check-sat)\n'
base.instance=instance
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):base.check(n,True)
