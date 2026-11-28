from itertools import combinations

# Order: x,y,z,t,a,b
mod_edges={(0,1),(1,2),(2,3),(0,4),(1,4),(2,4),(3,4),(1,5),(2,5),(4,5)}
mod_w=(0,1,1,0,2,2)

def adjlists(n,edges):
    adj=[set() for _ in range(n)]
    for a,b in edges:
        adj[a].add(b)
        adj[b].add(a)
    return adj

def comps(vertices, adj):
    vertices=set(vertices)
    out=[]
    while vertices:
        start=vertices.pop()
        stack=[start]
        seen={start}
        while stack:
            for nxt in adj[stack.pop()] & vertices:
                vertices.remove(nxt)
                seen.add(nxt)
                stack.append(nxt)
        out.append(seen)
    return out

mod_adj=adjlists(6,mod_edges)
for mask in range(64):
    R={i for i in range(6) if mask>>i & 1}
    h=sum(S.isdisjoint({4,5}) for S in comps(R,mod_adj))
    assert h<=2 and 3*h<=2*(6-len(R))

def create(m,l):
    N=6*m+l
    E={(6*i+a,6*i+b) for i in range(m) for a,b in mod_edges}
    E.update(combinations((6*i+a for i in range(m) for a in (4,5)),2))
    E.update((u,v) for u in range(N) for v in range(u+1,N) if v>=6*m)
    return N,E,mod_w*m+(4,)*l

def mst(m,l):
    N,E,W=create(m,l)
    parent=list(range(N))
    def root(v):
        while parent[v]!=v:
            parent[v]=parent[parent[v]]
            v=parent[v]
        return v
    cost=count=0
    for t,i,j in sorted((W[i]+W[j],i,j) for i,j in E):
        a,b=map(root,(i,j))
        if a!=b:
            parent[a]=b
            count+=1
            cost+=t
    assert count==N-1
    assert cost==13*m+4*l-4 and 2*sum(W)==12*m+8*l

    exact_cut={6*i+j for i in range(m) for j in (1,2,4)}|set(range(6*m,N))
    c=len(comps(set(range(N))-exact_cut,adjlists(N,E)))
    assert len(exact_cut)==3*m+l and c==2*m+1

    tree={(6*i+a,6*i+b) for i in range(m) for a,b in [(0,1),(2,3),(1,2),(0,4),(1,5)]}
    tree.update((4,6*i+4) for i in range(1,m))
    tree.update((0,u) for u in range(6*m,N))
    assert tree<=E and len(tree)==N-1 and len(comps(range(N),adjlists(N,tree)))==1
    assert sum(W[i]+W[j] for i,j in tree)==cost
    tree.remove((0,6*m+1))
    tree.add((6*m,6*m+1))
    assert tree<=E and len(tree)==N-1 and len(comps(range(N),adjlists(N,tree)))==1
    assert sum(W[i]+W[j] for i,j in tree)==cost+4
    return N,cost,2*sum(W),len(exact_cut),c

print("Verified all 64 module survivor cuts.")
for m,l in [(12,2),(13,2),(16,3),(44,10)]:
    print("n, MST, 2Σw, exact cut size, resulting components:",mst(m,l))
