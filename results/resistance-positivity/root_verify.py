from itertools import combinations
from fractions import Fraction

# Path vertices 0,1,2,3. Universal-in-module port 4; middle-only port 5.
local=[(0,1),(1,2),(2,3),(4,0),(4,1),(4,2),(4,3),(5,1),(5,2),(4,5)]
u=[0,1,1,0,2,2]
def comps(verts,edges):
    blocks=[]
    todo=set(verts)
    while todo:
        C={todo.pop()}
        while True:
            N={v for a,b in edges for w,v in ((a,b),(b,a)) if w in C and v in todo}
            if not N: break
            C.update(N); todo.difference_update(N)
        blocks.append(C)
    return blocks
for mask in range(64):
    keep={i for i in range(6) if mask>>i&1}
    h=sum(not (c&{4,5}) for c in comps(keep,local))
    assert h<=2 and 3*h<=2*(6-len(keep))
def build(m):
    w=u*m+[4,4]; n=len(w)
    edges={tuple(sorted((6*i+a,6*i+b))) for i in range(m) for a,b in local}
    ports=[6*i+a for i in range(m) for a in [4,5]]
    edges.update(combinations(ports,2))
    edges.update((i,j) for j in (n-2,n-1) for i in range(j))
    return w,edges
for m in [12,13]:
    w,E=build(m)
    n=len(w)
    parent=list(range(n))
    def find(v):
        while parent[v]!=v:
            v=parent[v]
        return v
    mst=0; T=[]
    for a,b in sorted(E,key=lambda e:(w[e[0]]+w[e[1]],e)):
        ra,rb=find(a),find(b)
        if ra!=rb:
            parent[ra]=rb
            mst+=w[a]+w[b]
            T.append((a,b))
    assert len(T)==n-1
    assert mst==9*m+4*(m+1)
    assert 2*sum(w)==12*m+16
    assert (0,n-2) in T and (0,n-1) in T
    T.remove((0,n-1)); T.append((n-2,n-1))
    assert len(comps(range(n),T))==1
    assert sum(w[a]+w[b] for a,b in T)==mst+4
    S={n-2,n-1}|{6*i+a for i in range(m) for a in (1,2,4)}
    c=len(comps(set(range(n))-S,E))
    assert len(S)==3*m+2 and c==2*m+1
    print(n, len(E), Fraction(len(S),c), mst, 2*sum(w), mst+4)
