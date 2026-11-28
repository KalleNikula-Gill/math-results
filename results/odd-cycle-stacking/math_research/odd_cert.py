"""All-n lower-bound verifier. Local/offline, standard Python only.
Certifies stack(C_(2n+1)) >= 5*2**(n-1)-3 for n>=3, using the witness
5*2**(n-1)-6 at vertex 0 and one at each of n-1,n+1.  See notes."""
from forest import calc, divisions
from fit import solve,cat
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
def template():
 rows=defaultdict(list)
 for n in range(3,15):
  H=2**(n-1);T,F=calc(2*n+1,[n-1,n+1])
  for x in range(2*n+1):
   side,d,reg=cat(n,x,2)
   for k,A in enumerate([T,F]):
    for s,r in product(range(4),range(3)):
     rows[side,reg,n%2,d%2,k,s,r].append(([H,2**d,1],A[s][x][r]))
 return {k:solve(v,3) for k,v in rows.items()}
D=template()
assert all(v is not None for v in D.values())
def slacks(side,d,g):
 # d=dist(0,x), g=n-d.
 n=d+g;L=2*n+1;H=2**(n-1)
 x=side*d%L
 def val(k,s,r,y):
  side0,e,reg=cat(n,y,2)
  a,b,c=D[side0,reg,n%2,e%2,k,s,r]
  return a*H+b*(2**e)+c
 A=[[[[val(k,s,r,y) for r in range(3)] for s in range(4)] for k in range(2)] for y in [(x-1)%L,x,(x+1)%L]]
 # use cyclic order (x-1,x,x+1), even at boundary.
 T,F=A[1]
 E=[]
 for t,u in [(1,0),(0,1)] if False else []:pass
 if d==0:E.append(1-T[0][1])
 if x==n-1:E.append(-T[1][0])
 if x==n+1:E.append(-T[2][0])
 for s,r in product(range(4),range(3)):
  E.append(T[s][r]-F[s][r])
  for t,u in divisions(s):
   for a in range(3):
    b=(r-a)%3
    E.append(F[t][a]+F[u][b]-F[s][r])
    for N in (A[0][0],A[2][0]):
     E.append(N[t][a]+N[u][b]-T[s][r])
 E.append(F[3][(5*H)%3]-(5*H-3))
 return E
def run():
 count=0; regions=0
 # d=0,1, or >=2 of a fixed parity. g=0,1,2,3 or >=4 of a fixed parity.
 for side in [-1,1]:
  for d0,dvar in [(0,0),(1,0),(2,1),(3,1)]:
   if not d0 and side<0: continue
   for g0,gvar in [(0,0),(1,0),(2,0),(3,0),(4,1),(5,1)]:
    d,g=d0,g0
    if d+g<3:
     if dvar:d+=2
     elif gvar:g+=2
     else:continue
    regions+=1
    z=slacks(side,d,g)
    zd=slacks(side,d+2,g) if dvar else z
    zg=slacks(side,d,g+2) if gvar else z
    zdg=slacks(side,d+2,g+2) if dvar and gvar else zd if dvar else zg
    assert len(z)==len(zd)==len(zg)==len(zdg)
    for j,(a,b,c,h) in enumerate(zip(z,zd,zg,zdg)):
     count+=1
     assert min(a,b-a,c-a,h-b-c+a)>=0,(side,d,g,j,(a,b,c,h))
 print('All universal certificate inequalities passed.',regions,'regions;',count,'local inequalities.')
if __name__=='__main__':run()
