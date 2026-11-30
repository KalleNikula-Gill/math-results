"""Independent exact audit of root's 3-dimensional anchored weak tiling."""
from collections import deque
from itertools import product
S = {
 (0,1,2),(0,2,1),(0,2,3),(0,3,2),(1,0,2),(1,2,0),
 (2,0,0),(2,1,1),(2,1,3),(2,2,2),(2,3,1),(2,3,3),
 (3,0,2),(3,2,0),
}
O=(0,0,0)
C=((-4,-2,-3),(-4,-3,-2),(-5,-4,-2),(-4,-5,-2),(-3,-4,-2),(-2,-3,-3),(-3,-2,-4))
def resid(q):return tuple(x%4 for x in q)
def W(q):
 q=resid(q);return 2*(q==O)+(q in S)
def cover(z):
 return tuple(q for e in product((0,1),repeat=3) if W(q:=tuple(x-y for x,y in zip(z,e))))
for z in product(range(4),repeat=3):
 A=cover(z);assert sum(W(q) for q in A)==2,(z,A)
 assert sorted(W(q) for q in A) in ([2],[1,1])
assert len(set(C))==7
for i,a in enumerate(C):
 b=C[(i+1)%len(C)]
 assert resid(a) in S and resid(b) in S
 assert max(abs(x-y) for x,y in zip(a,b))==1
 z=tuple(max(x,y) for x,y in zip(a,b));assert set(cover(z))=={a,b}
 print('edge',a,b,'cell',z)
def adj(q):
 for e in product((-1,0,1),repeat=3):
  if not any(e):continue
  p=tuple(x+y for x,y in zip(q,e))
  if resid(p) in S:yield p
r=C[0];Q=deque([r]);picked={resid(r):r};edges=[]
while Q:
 a=Q.popleft()
 for b in adj(a):
  if resid(b) not in picked:
   picked[resid(b)]=b;Q.append(b);edges.append((resid(a),resid(b)))
assert set(picked)==S
print('quotient spanning tree:',edges)
goals={tuple(x+4*(i==j) for i,x in enumerate(r)) for j in range(3)}
seen={r:None};Q=deque([r])
while Q and not goals.issubset(seen):
 a=Q.popleft()
 for b in adj(a):
  if b not in seen:seen[b]=a;Q.append(b)
assert goals.issubset(seen)
for a in sorted(goals):
 path=[]; b=a
 while b is not None:path.append(b);b=seen[b]
 print('voltage path',tuple(reversed(path)))
print('All cells exact; actual odd cycle; quotient graph and full infinite overlap graph both connected.')
