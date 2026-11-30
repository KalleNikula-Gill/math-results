"""Separate checker: exact support enumeration in the flat-complement plane dual."""
import ast, re, sys, itertools, collections, math
from pathlib import Path
from functools import lru_cache

def count_block(cells):
    # Integer oblique coordinates, positive determinant into the Euclidean plane.
    corners=lambda s,x,y: ((x,y),(x+1,y),(x,y+1)) if s==0 else ((x+1,y+1),(x,y+1),(x+1,y))
    incidence=collections.defaultdict(list)
    vert=collections.Counter()
    centers=[]
    for i,v in enumerate(cells):
        c=corners(*v)
        vert.update(c)
        centers.append(tuple(map(sum,zip(*c))))
        for e in itertools.combinations(c,2): incidence[tuple(sorted(e))].append(i)
    assert len(set(cells))==len(cells)
    E=[tuple(z) for z in incidence.values() if len(z)==2]
    A=[[] for c in cells]
    for i,j in E:
        A[i].append(j); A[j].append(i)
    reached={0}; queue=[0]
    for i in queue:
        for j in A[i]:
            if j not in reached:
                reached.add(j); queue.append(j)
    assert len(reached)==len(cells)
    for i,a in enumerate(A):
        x,y=centers[i]
        a.sort(key=lambda j:math.atan2(centers[j][1]-y,centers[j][0]-x))
    face={}
    nf=0
    for i,a in enumerate(A):
        for j in a:
            if (i,j) in face:continue
            u,v=i,j
            while (u,v) not in face:
                face[u,v]=nf
                u,v=v,A[v][(A[v].index(u)+1)%len(A[v])]
            assert (u,v)==(i,j)
            nf+=1
    if not E:return (0,sum(c==6 for c in vert.values()),1,0)
    assert nf==len(E)-len(cells)+2
    de=collections.Counter(tuple(sorted((face[i,j],face[j,i]))) for i,j in E)
    loops=sum(k for (i,j),k in de.items() if i==j)
    groups=[(i,j,(1<<k)-1,(1<<k)-1-k) for (i,j),k in sorted(de.items()) if i!=j]
    N=len(groups)
    # For fixed simple support, a support bridge must be picked with multiplicity >=2;
    # other present groups permit any nonempty choice. Tarjan bridges counted afresh.
    def contribution(s):
        B=[[] for _ in range(nf)]
        included=[]
        while s:
            bit=s&-s; g=bit.bit_length()-1; s-=bit
            i,j,nz,atleast2=groups[g]; B[i].append((j,g));B[j].append((i,g));included.append(g)
        used=[-1]*nf; cuts=set(); time=0
        def go(i,fromedge):
            nonlocal time
            t=time; used[i]=t; time+=1
            low=t
            for j,g in B[i]:
                if g==fromedge:continue
                if used[j]<0:
                    child=go(j,g)
                    if child>t:cuts.add(g)
                    low=min(low,child)
                else:low=min(low,used[j])
            return low
        for i in range(nf):
            if used[i]<0:go(i,-1)
        return math.prod(groups[g][3 if g in cuts else 2] for g in included)
    return len(E),sum(c==6 for c in vert.values()),(1<<loops)*sum(map(contribution,range(1<<N))),N

def parse(path):
    for line in Path(path).read_text().splitlines():
        m=re.match(r'^(-?\d+) (\(\d+, \d+, \d+, \d+\)) (\(\(.*\)\))$',line)
        if m:
            yield int(m[1]),ast.literal_eval(m[2]),ast.literal_eval(m[3])
def main(path):
    from sympy import factorint
    vs=collections.Counter()
    side={1:collections.Counter(),-1:collections.Counter()}
    totals={1:collections.Counter(),-1:collections.Counter()}
    nx=0
    for c,(n,e,I,t),coords in parse(path):
        j,v,u,ngroups=count_block(coords)
        assert len(coords)==n and (j,v,u)==(e,I,t),(c,n,e,I,t,j,v,u)
        fs=factorint(t)
        assert math.prod(int(p)**int(k) for p,k in fs.items())==t
        fs[2]=fs.get(2,0)+1-n
        sign=1 if c>0 else -1
        for p,k in fs.items():
            vs[p]+=c*k;side[sign][p]+=abs(c)*k
        w=totals[sign]
        w['pieces']+=abs(c)
        w['block_cells']+=abs(c)*n
        w['rank']+=abs(c)*(e-n+1)
        w['interior']+=abs(c)*I
        print('block',nx,'verified',n,e,I,t,c,'groups',ngroups,flush=True)
        nx+=1
    assert nx and all(v==0 for v in vs.values()),{p:k for p,k in vs.items() if k}
    assert totals[1]['rank']!=totals[-1]['rank'] and totals[1]['interior']!=totals[-1]['interior']
    print('ALL VERIFIED',nx,dict(totals[1]),dict(totals[-1]))
    print('Normalized common count prime exponents:', sorted((int(p),int(e)) for p,e in side[1].items() if e))
if __name__=='__main__':
    main(sys.argv[1])
