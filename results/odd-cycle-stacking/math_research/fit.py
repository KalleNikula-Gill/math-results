from forest import *
import fractions as fr
from itertools import combinations
from collections import defaultdict
import pickle,os
def dsamples():
 if os.path.exists('tab.pkl'):return pickle.load(open('tab.pkl','rb'))
 data={}
 for n in range(3,21):
  data[n]=calc(2*n+1,[n-1,n+1])
 pickle.dump(data,open('tab.pkl','wb'));return data
def solve(rows,K):
 # RREF
 a=[]; piv=[]
 for x,y in rows:
  row=[fr.Fraction(t) for t in x+[y]]
  for ar,j in zip(a,piv):
   fac=row[j];row=[v-fac*w for v,w in zip(row,ar)]
  ind=next((i for i in range(K) if row[i]),None)
  if ind is None:
   if row[-1]:return
   continue
  fac=row[ind];row=[v/fac for v in row]
  a.append(row);piv.append(ind)
 sol=[0]*K
 for ar,i in reversed(list(zip(a,piv))):sol[i]=ar[-1]-sum(sol[j]*ar[j] for j in range(K) if i!=j)
 return sol
def cat(n,x,B=1):
 sign=1 if x<=n else -1; d=x if sign>0 else 2*n+1-x;return sign,d,'r' if d==0 else 'h'+str(n-d) if n-d<B+1 else 'i'
def tables():
 data=dsamples()
 for B in [1,2,3]:
  rows=defaultdict(list)
  for n,(T,F) in data.items():
   N=2*n+1
   if n<5:continue
   for x in range(N):
    sign,d,reg=cat(n,x,B)
    for s in range(4):
     for r in range(3):
      rows[sign,reg,n%2,d%2,s,r].append(([2**(n-1),2**d,1],T[s][x][r]))
  Nbad=0
  for k,r in rows.items():
   f=solve(r,3)
   if f is None:
    if Nbad<20:print(B,'bad',k,'e.g.',r[:4])
    Nbad+=1
  print(B,'bad total',Nbad,'of',len(rows))
if __name__=='__main__':tables()
