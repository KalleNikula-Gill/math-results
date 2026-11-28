# Min initial heavy pebbles at vertex 0 in a single merged tree or forest, mod 3.
# Standard grammar: colored subset S children partition, both at same neighbor.
from itertools import product
INF=10**100
def conv(dst,l,r):
 change=False
 for a in range(3):
  if l[a]==INF: continue
  for b in range(3):
   k=(a+b)%3
   if l[a]+r[b]<dst[k]:
    dst[k]=l[a]+r[b];change=True
 return change
def divisions(s):
 t=s
 while True:
  if t<=s^t:yield t,s^t
  if not t:return
  t=(t-1)&s
def calc(N,pos):
 K=1<<len(pos); T=[[[INF]*3 for _ in range(N)] for s in range(K)]
 T[0][0][1]=1
 for k,x in enumerate(pos):T[1<<k][x][0]=0
 for s in range(K):
  ch=True
  while ch:
   ch=False
   for x in range(N):
    for y in {(x+1)%N,(x-1)%N}:
     for t,u in divisions(s):ch|=conv(T[s][x],T[t][y],T[u][y])
 F=[[row[:] for row in ts] for ts in T]
 for s in range(K):
  ch=True
  while ch:
   ch=False
   for x in range(N):
    for t,u in divisions(s):ch|=conv(F[s][x],F[t][x],F[u][x])
 return T,F
def limits(N,pos):
 t,f=calc(N,pos);return [min(row[z] for row in f[-1]) for z in range(3)]
if __name__=='__main__':
 for n in range(2,20):
  pos=[n-1,n+1]; l=limits(2*n+1,pos)
  print(n,l,max(l)-3,5*2**(n-1)-6)
