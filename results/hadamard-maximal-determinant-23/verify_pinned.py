#!/usr/bin/env python3
"""Search the high Gram band with a prescribed block of two -5 entries."""
import sys
from verify_order23 import SCALE, SQUARE, TARGET, determinant, matrix_from_blocks, verify_high_band
from verify_three_minus import pinned_blocks, simple_completion_maximum

def visit(program,K,label):
    r=len(K)
    seeds=[str(r) + " " + " ".join(str(a) for row in K for a in row)]
    def add(b, profiles, F):
        G=matrix_from_blocks(K, b, [[v]*s for v,s in zip(profiles,b)])
        assert F % SCALE == 0
        # The small Schur determinant is exact for every seed. Additionally
        # check full dimension on the first seed and periodically thereafter.
        if len(seeds)%1000==1:
            assert determinant(G)==F
        graph=[sum(1<<j for j,a in enumerate(row) if a in (3,7)) for row in G]
        seeds.append(str(F//SCALE) + " " + " ".join(map(str,graph)))
    simple_completion_maximum(K,add)
    print("pinned seed count",label,len(seeds)-1,flush=True)
    verify_high_band(program,TARGET,"--pinned","\n".join(seeds)+"\n")

def verify_bipartite_extensions(K):
    """Independent full-size Bareiss checks for every first reverse step."""
    from itertools import combinations_with_replacement, product
    b=(3,4,4,4)
    D=matrix_from_blocks(K,b,[[(-1,)*7]*s for s in b])
    choices=0
    kept=[]
    for first in product(range(4),range(5),range(4)):
        for last in combinations_with_replacement(range(5),3):
            counts=first+last
            w=[a for s,h in zip((3,4,3,4,4,4),counts)
               for a in ((3,)*h+(-1,)*(s-h))]
            F=determinant([row+[a] for row,a in zip(D,w)] + [w+[23]])
            choices+=1
            if F>=SQUARE:
                kept.append((counts,F))
    assert choices==2800
    assert kept==[((0,0,3,0,0,0),SCALE*440099578125000000)]
    print("bipartite extensions",choices,"qualifying",len(kept),flush=True)

if __name__=="__main__":
    run=sys.argv[1]
    if sys.argv[2]=="K34":
        K=[[23 if i==j else 3 if (i<3)!=(j<3) else -1 for j in range(7)]
           for i in range(7)]
        visit(run,K,"K3,4")
        verify_bipartite_extensions(K)
    else:
        r=int(sys.argv[2])
        exc=[(0,1),(0,2)] if r==3 else [(0,1),(2,3)]
        blocks=dict(pinned_blocks(r,exc))
        for m in map(int,sys.argv[3:]):
            visit(run,blocks[m],(r,m))
