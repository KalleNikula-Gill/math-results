"""Independent exact connected-partition counter via spanning subgraphs of the planar dual."""
from itertools import combinations
from collections import Counter,defaultdict
from functools import lru_cache

def corners(p):
    s,x,y=p
    if not s:return ((x,y),(x+1,y),(x,y+1))
    return ((x+1,y+1),(x+1,y),(x,y+1))

def neighbor(p,d):
    s,x,y=p
    if d==1:x+=2*s-1
    if d==2:y+=2*s-1
    return (1-s,x,y)

def geometry(S):
    assert len(S)==len(set(S));S=set(S)
    ed=defaultdict(list)
    vertices=Counter()
    for p in S:
        C=corners(p);vertices.update(C)
        for a,b in combinations(C,2):ed[frozenset((a,b))].append(p)
    E={frozenset(ps) for ps in ed.values() if len(ps)==2}
    per=sum(len(ps)==1 for ps in ed.values())
    v6=sum(x==6 for x in vertices.values())
    assert all(0<x<=6 for x in vertices.values())
    assert per==3*len(S)-2*len(E)
    assert E=={frozenset((p,neighbor(p,i))) for p in S for i in range(3) if neighbor(p,i) in S}
    reach={next(iter(S))};Q=list(reach)
    for a in Q:
        for d in range(3):
            z=neighbor(a,d)
            if z in S and z not in reach:reach.add(z);Q.append(z)
    assert reach==S
    return len(E),per,v6

def masks(M):
    q=M
    while q:
        yield q
        q=(q-1)&M

def dual_count(S):
    S=set(S)
    E,p,v6=geometry(S)
    faces={}
    D={p:[d for d in range(3) if neighbor(p,d) in S] for p in S}
    f=0
    for p in S:
        for d in D[p]:
            if (p,d) in faces:continue
            q,i=p,d
            while (q,i) not in faces:
                faces[q,i]=f
                q=neighbor(q,i)
                i=next((i+j)%3 for j in range(1,4) if (i+j)%3 in D[q])
            assert (q,i)==(p,d)
            f+=1
    if not E:
        assert len(S)==1
        return 1
    assert f==E-len(S)+2
    weight=[[0]*f for _ in range(f)]
    loops=0
    for (p,d),a in faces.items():
        if p[0]==1:continue
        b=faces[neighbor(p,d),d]
        if a==b:loops+=1
        else:weight[a][b]+=1;weight[b][a]+=1
    assert loops+sum(map(sum,weight))//2==E

    @lru_cache(None)
    def between(A,B):
        return sum(weight[a][b] for a in range(f) if A>>a&1 for b in range(f) if B>>b&1)

    def e(A):
        return between(A,A)//2

    @lru_cache(None)
    def connected(A):
        r=A&-A
        return 2**e(A)-sum(connected(T|r)*2**e(A^(T|r))
            for T in [0,*masks(A^r)] if T!=(A^r))

    @lru_cache(None)
    def branches(T,A):
        if not A:return 1
        r=A&-A
        return sum(between(T,W|r)*connected(W|r)*branches(T,A^(W|r))
            for W in [0,*masks(A^r)])

    @lru_cache(None)
    def bridgefree(A):
        r=A&-A
        return connected(A)-sum(bridgefree(T|r)*branches(T|r,A^(T|r))
            for T in [0,*masks(A^r)] if T!=(A^r))

    @lru_cache(None)
    def arbitrary(A):
        if not A:return 1
        r=A&-A
        return sum(bridgefree(T|r)*arbitrary(A^(T|r)) for T in [0,*masks(A^r)])

    return (1<<loops)*arbitrary((1<<f)-1)

def h(p):
    s,x,y=p
    return 2*x+y+s

def line(t,y):
    return t%2,t//2,y

def paste(S,T,gap=4):
    S,T=set(S),set(T)
    a=max(S,key=lambda p:(h(p),p))
    b=min(T,key=lambda p:(h(p),p))
    dy=a[2]-b[2]
    dx=(h(a)+gap-h(b)-dy+1)//2
    T={(s,x+dx,y+dy) for s,x,y in T}
    b=(b[0],b[1]+dx,b[2]+dy)
    assert h(b)-h(a) in (gap,gap+1) and a[2]==b[2]
    C={line(t-a[2],a[2]) for t in range(h(a)+1,h(b))}
    assert not (C&S or C&T or S&T)
    return S|C|T,len(C)+1

def pad(S,k):
    a=max(S,key=lambda p:(h(p),p))
    C={line(t-a[2],a[2]) for t in range(h(a)+1,h(a)+k+1)}
    assert not C&S
    return S|C

if __name__=="__main__":
    import sys,re
    for f in sys.argv[1:]:
        Q=0
        for l in open(f):
            if not l[0].isdigit():continue
            n,e,v,T=map(int,l.split()[:4])
            S=[tuple(map(int,c.split(','))) for c in re.findall(r"\(([^)]+)\)",l)]
            assert geometry(S)==(e,3*n-2*e,v)
            assert dual_count(S)==T,(f,n,e,T,dual_count(S))
            Q+=1
        print(f,Q,"counts independently verified")
