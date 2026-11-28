"""Exact rational diagnostic for the final re-embedding branch.

This does not establish the general proof (PROOF.md does).
"""
from fractions import Fraction as Q
from itertools import combinations

def F(x):return Q(str(x))
class T:
 def __init__(self):self.adj={};self.marks={}
 def add(self,u,v,d):
  d=F(d);self.adj.setdefault(u,{})[v]=d;self.adj.setdefault(v,{})[u]=d
 def mark(self,n,p):self.marks[n]=p
 def ds(self,p):
  R={p:Q(0)};S=[p]
  for v in S:
   for u,d in self.adj[v].items():
    if u not in R:R[u]=R[v]+d;S.append(u)
  return R
 def mat(self):return [[int(u!=v and self.ds(a)[b]<=1) for v,b in self.marks.items()] for u,a in self.marks.items()]
 def hull(self,M=None):
  use=set(self.marks if M is None else M)
  pts={self.marks[i] for i in use}
  if not pts:return T(),Q(0)
  A={p:set(nb) for p,nb in self.adj.items()}
  L=[p for p in A if len(A[p])==1 and p not in pts]
  for p in L:
   a,=A[p]
   A[a].remove(p);del A[p]
   if len(A[a])==1 and a not in pts:L.append(a)
  R=T()
  for p,nb in A.items():
   for q in nb:R.add(p,q,self.adj[p][q])
  for i in self.marks:
   if i in use:R.mark(i,self.marks[i])
  return R,sum(self.adj[p][q] for p in A for q in A[p])/2

def tough(mat):
 n=len(mat); adj=[sum(a<<j for j,a in enumerate(r)) for r in mat]
 for S in range(1<<n):
  A=((1<<n)-1)^S;c=0
  while A:
   c+=1
   w=(A&-A).bit_length()-1
   Q=[w];A^=1<<w
   for w in Q:
    B=A&adj[w];A^=B
    while B:
     b=B&-B;B^=b;Q.append(b.bit_length()-1)
   if c>=2 and S.bit_count()<2*c: return False
 return True

def bad4():
 T0=T()
 for i in range(2):T0.mark('u'+str(i),'u')
 for l in ('A','B'):
  T0.add('u',l,'.27')
  for i in range(4):T0.mark(l+str(i),l)
  for i in range(2):
   a=l+'leaf'+str(i);T0.add(l,a,'.51');T0.mark(a,a)
 T0.add('u','w','.23');T0.add('w','p','.03')
 for v,h,d in [('x','p','.55'),('y','p','.43'),('z','w','.41')]:T0.add(h,v,d);T0.mark(v,v)
 return T0

def check(T0,r):
 U=T0.ds(T0.marks[r])
 x=max(T0.marks,key=lambda v:U[T0.marks[v]])
 V=T0.ds(T0.marks[x])
 N=[v for v in T0.marks if v!=x and V[T0.marks[v]]<=1]
 y,z=sorted(N,key=lambda v:U[T0.marks[v]],reverse=True)[:2]
 assert (x,y,z)==('x','y','z')
 sub=set(T0.marks)-{x,y,z}
 T1,L1=T0.hull(sub);T2,L2=T0.hull();assert tough(T2.mat()) and tough(T1.mat())
 assert L2-L1==Q(165,100)
 u='u'
 D=T0.ds(u)
 dy,dz=D['y'],D['z']
 s=(dy+dz-1)/2
 assert 0<=s<=min(dy,dz)
 T1.add(u,'newstem',s)
 for v,d in [('y',dy),('z',dz)]:
  T1.add('newstem',v,d-s);T1.mark(v,v)
 assert tough(T1.mat())
 for p,q in combinations(T1.marks,2):
  old=T0.ds(T0.marks[p])[T0.marks[q]]
  new=T1.ds(T1.marks[p])[T1.marks[q]]
  assert p in ('y','z') and q in ('y','z') or new==old
  assert (old<=1)==(new<=1)
 _,L3=T1.hull()
 assert L2-L3<=Q(1,2)
 print('exact tough hard case: n,L:',len(T0.marks),L2,'triple loss',L2-L1,
       're-embedded n,L:',len(T1.marks),L3,'loss',L2-L3)

if __name__=='__main__':check(bad4(),'Aleaf0')
