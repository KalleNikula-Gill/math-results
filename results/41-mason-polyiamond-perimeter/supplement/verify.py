from collections import defaultdict, deque
from math import prod
import itertools

C12 = [(1,0,0),(0,0,1),(1,-1,1),(0,-1,1),(1,-1,0),(0,-1,0),
       (1,-1,-1),(0,0,-1),(1,0,-1),(0,1,-1),(1,1,-1),(0,1,0)]
C6 = [(1,0,0),(0,0,1),(1,-1,1),(0,-1,1),(1,-1,0),(0,0,0)]

def build(cycle, copies, left, right, tail):
    b={(s,i+5*a,j) for a in range(copies) for s,i,j in cycle}
    for a in range(copies-1):
        b.update((r%2,r//2,0) for r in range(10*a+right+1,10*(a+1)+left))
    end=10*(copies-1)+right
    b.update((r%2,r//2,0) for r in range(end+1,end+tail+1))
    return b

def verts(cell):
    s,i,j=cell
    return [(i+1,j),(i,j+1), (i+1,j+1) if s else (i,j)]

def edges(cell):
    return [tuple(sorted(e)) for e in itertools.combinations(verts(cell),2)]

def neighbours(cell):
    s,i,j=cell
    return [(1-s,i,j), (1-s,i+(1 if s else -1),j), (1-s,i,j+(1 if s else -1))]

def inspect(b):
    inc=defaultdict(list)
    for cell in b:
        for side in edges(cell):
            inc[side].append(cell)
    assert all(len(x) in (1,2) for x in inc.values())
    allE={frozenset(x) for x in inc.values() if len(x)==2}
    A={u: set(neighbours(u)) & b for u in b}
    assert allE=={frozenset((u,v)) for u in b for v in A[u]}
    assert sum(len(a) for a in A.values())==2*len(allE)
    def comp(start, banned=None, allowed=None):
        reached={start}; queue=[start]
        for u in queue:
            for v in A[u]:
                if (allowed is None or v in allowed) and frozenset((u,v))!=banned and v not in reached:
                    reached.add(v); queue.append(v)
        return reached
    assert comp(next(iter(b)))==b
    bridges={e for e in allE if len(comp(next(iter(e)),e))!=len(b)}
    for e in bridges:
        u,v=e; A[u].remove(v); A[v].remove(u)
    unseen=set(b)
    cycles=[]
    while unseen:
        c=comp(next(iter(unseen)), allowed=unseen)
        unseen-=c
        if len(c)>1:
            assert len(c)>=3 and all(len(A[u])==2 for u in c)
            cycles.append(len(c))
    # Exterior boundary from independent void flood fill, to state convention.
    ix=[i for s,i,j in b]; jx=[j for s,i,j in b]
    window={(s,i,j) for s in range(2) for i in range(min(ix)-2,max(ix)+3) for j in range(min(jx)-2,max(jx)+3)}
    start=(0,min(ix)-2,min(jx)-2)
    exterior={start}; queue=[start]
    for u in queue:
        for v in neighbours(u):
            if v in window and v not in b and v not in exterior:
                exterior.add(v); queue.append(v)
    external=sum(v in exterior for u in b for v in neighbours(u))
    exposed=sum(len(x)==1 for x in inc.values())
    assert exposed==3*len(b)-2*len(allE)
    return len(b),len(allE),exposed,external,len(bridges),sorted(cycles),2**len(bridges)*prod(2**c-c for c in cycles)

boards=build(C12,7,-2,2,0), build(C6,8,-1,1,17)
P,Q=map(inspect,boards)
assert P[:3]==(114,120,102) and Q[:3]==(114,121,100)
assert P[4:6]==(36,[12]*7) and Q[4:6]==(73,[6]*8)
assert P[-1]>Q[-1]
for name,result in zip(("P","Q"),(P,Q)): print(name, result)
P_out,Q_out=map(inspect,(build(C6,2,-1,1,0),build(C12,1,-2,2,7)))
assert P_out[:4]==(19,20,17,17) and Q_out[:4]==(19,19,19,16)
assert P_out[-1]==861184 > Q_out[-1]==522752
print("Exterior-only interpretation:", P_out, Q_out)
# Numeric amplification by simple terminal paths on both boards.
b=256
P_large,Q_large=map(inspect,(build(C12,7,-2,2,b),build(C6,8,-1,1,17+b)))
assert P_large[:4]==(370,376,358,337) and Q_large[:4]==(370,377,356,356)
assert P_large[-1]==(P[-1]<<b) and Q_large[-1]==(Q[-1]<<b)
print("Amplified P:",P_large[-1])
print("Amplified Q:",Q_large[-1])
