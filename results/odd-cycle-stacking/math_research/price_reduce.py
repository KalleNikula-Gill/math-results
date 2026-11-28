from price_profiles import *
import numpy as np
def minimal(n):
 N=2*n+1;s=5*(1<<(n-1))-3;p=profiles(n)
 w=np.array([[2**i for i in a]for a in p]);den=np.sum(w,axis=1)*2-s
 # orient candidate dominated f differently; because g=0 wherever f min, align min to f position 0
 W=[];IDX=[]
 for j,v in enumerate(w):
  for y in [v,v[::-1]]:
   for k in np.where(y==1)[0]:W.append(np.roll(y,-k)-1);IDX.append(j)
 W=np.array(W);d=den[IDX]
 res=[]
 for j,x in enumerate(w):
  dom=np.all(W*den[j]<=(x-1)*d[:,None],axis=1)
  for idx in np.where(dom)[0]:
   if IDX[idx]!=j:break
  else:res.append(p[j])
 return res
if __name__=='__main__':
 for n in range(7,19):
  a=minimal(n);print(n,len(a),end=' ')
  if n==7:
   for z in a:print(z)
  else: print()
