from collections import defaultdict
from itertools import combinations
from math import prod

C6 = {(1,0,0),(0,0,1),(1,-1,1),(0,-1,1),(1,-1,0),(0,0,0)}
theta = C6 | {(0,1,0),(1,1,-1),(0,1,-1),(1,0,-1)}

def vertices(cell):
    s,i,j=cell
    return [(i+1,j),(i,j+1),(i+1,j+1) if s else (i,j)]

def sides(cell):
    return (tuple(sorted(e)) for e in combinations(vertices(cell),2))

def induced(board):
    inc=defaultdict(list)
    for cell in board:
        for side in sides(cell): inc[side].append(cell)
    assert all(len(u)<=2 for u in inc.values())
    return {frozenset(u) for u in inc.values() if len(u)==2}, sum(len(u)==1 for u in inc.values())

def translate(u,a):
    return (u[0],u[1]+3*a,u[2])

def row(r):
    return (r%2,r//2,0)

def block_chain(tile, copies, left, right, tail):
    board={translate(u,a) for u in tile for a in range(copies)}
    be,_=induced(tile)
    expect={frozenset(translate(u,a) for u in e) for e in be for a in range(copies)}
    bridges=[]
    for a in range(copies-1):
        L,R=6*a+right,6*(a+1)+left
        board.update(map(row,range(L+1,R)))
        bridges.extend(frozenset((row(r),row(r+1))) for r in range(L,R))
    last=6*(copies-1)+right
    board.update(map(row,range(last+1,last+tail+1)))
    bridges.extend(frozenset((row(r),row(r+1))) for r in range(last,last+tail))
    expect.update(bridges)
    e,per=induced(board)
    assert e==expect
    return board,per,len(bridges)

def neighbors(u):
    s,i,j=u
    t=1 if s else -1
    return [(1-s,i,j),(1-s,i+t,j),(1-s,i,j+t)]

def outer(board):
    I=[i for s,i,j in board]; J=[j for s,i,j in board]
    i0,i1,j0,j1=min(I)-2,max(I)+2,min(J)-2,max(J)+2
    start=(0,i0,j0)
    queue=[start]; reached={start}
    for u in queue:
        for v in neighbors(u):
            s,i,j=v
            if i0<=i<=i1 and j0<=j<=j1 and v not in board and v not in reached:
                reached.add(v);queue.append(v)
    return sum(v in reached for u in board for v in neighbors(u))

def composition_count(tile):
    e,_=induced(tile); e=[tuple(a) for a in e]
    keys=set()
    for m in range(1<<len(e)):
        p={u:u for u in tile}
        def root(u):
            while p[u]!=u: u=p[u]
            return u
        for j,(u,v) in enumerate(e):
            if m>>j&1: p[root(u)]=root(v)
        classes=defaultdict(set)
        for u in tile: classes[root(u)].add(u)
        keys.add(frozenset(frozenset(v) for v in classes.values()))
    return len(keys)

assert len(theta)==10 and len(induced(theta)[0])==11
assert composition_count(theta)==1690 and composition_count(C6)==58
k=126
P,a,h=block_chain(theta,k,-1,2,6*k+8)
Q,b,g=block_chain(C6,2*k+1,-1,1,0)
assert len(P)==len(Q)==18*k+6
assert a==14*k+8==outer(P) and b==14*k+6==outer(Q)
assert h==9*k+5 and g==8*k
Tp=2**h*1690**k; Tq=2**g*58**(2*k+1)
assert Tp>Tq
print(f"Both boards: {len(P)} triangles; both hole-free by exterior flood/rerun.")
print(f"P perimeter {a}; tilings: {Tp}")
print(f"Q perimeter {b}; tilings: {Tq}")
print("digits:",len(str(Tp)),len(str(Tq)))
