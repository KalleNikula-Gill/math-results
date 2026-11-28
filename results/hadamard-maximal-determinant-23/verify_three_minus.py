#!/usr/bin/env python3
"""Check every exceptional-entry pattern with exactly three -5s and no 7."""
from itertools import combinations, permutations, product
from math import isqrt
from verify_order23 import (N, SCALE, SQUARE, adjugate, block_data, determinant,
                            partitions, quad, verify_relaxed_winner)

B22 = max(block_data(b)[-1] for b in partitions(22))

def pinned_blocks(size, exceptions):
    edges = [p for p in combinations(range(size), 2) if p not in exceptions]
    actions = []
    for perm in permutations(range(size)):
        def moved(e):
            return tuple(sorted((perm[e[0]], perm[e[1]])))
        if {moved(e) for e in exceptions} == set(exceptions):
            actions.append([edges.index(moved(e)) for e in edges])
    seen = set()
    for mask in range(1 << len(edges)):
        if mask in seen:
            continue
        for action in actions:
            seen.add(sum(1 << j for i, j in enumerate(action) if mask & (1 << i)))
        K = [[23 if i==j else -5 for j in range(size)] for i in range(size)]
        for h, (i, j) in enumerate(edges):
            K[i][j] = K[j][i] = 3 if mask & (1 << h) else -1
        yield mask, K


def simple_completion_maximum(K, record=None):
    """Return the largest typed completion at the threshold, or zero."""
    r = len(K)
    A, dK = adjugate(K), determinant(K)
    profiles = [(v, quad(A, v)) for v in product((-1, 3), repeat=r)
                if quad(A, v)*B22 <= dK*(23*B22-SQUARE)]
    if not profiles:
        return 0, None
    base = [sum(row)-2*row[i] for i, row in enumerate(A)]
    penalty = quad(K, base)
    catalogs = []
    for k in range(9):
        pool = []
        for v, cost in profiles:
            shifted = 8*cost + 2*k*sum(a*b for a,b in zip(v,base))
            pool.append((shifted, v, cost))
        catalogs.append((sorted(pool), k*k*penalty))

    best, witness = SQUARE, None
    m = N-r
    for b in partitions(m):
        L, _, beta, R, dD = block_data(b)
        d0 = dD*dK
        if d0 < best:
            continue
        weight = sum(beta)
        pool, pen = max(catalogs,
                        key=lambda c: 8*dK*weight*c[0][0][0]-R*c[1])
        c0 = pool[0][0]
        scale = 4*L*dK*r
        lo, hi = 0, scale+1
        while lo+1 < hi:
            mid = (lo+hi)//2
            if d0*(scale-mid)**r >= best*scale**r:
                lo = mid
            else:
                hi = mid
        max_shifted = (64*dK*(lo+1)+R*pen-1)//(8*dK)
        slack = max_shifted-weight*c0
        if slack < 0:
            continue
        # Both the ordinary trace bound and its affine minorant apply inside
        # the recursion. Equal-size cliques use nondecreasing profile indices.
        mincost = min(cost for _, cost in profiles)
        U = [0]*r
        chosen = []
        def visit(i, first, left, W):
            nonlocal best, witness
            if W > lo:
                return
            if i == len(b):
                if R*W + quad(A,U) >= R*(lo+1):
                    return
                E = [[4*L*x for x in row] + [0] for row in K] + [[0]*r+[4*L]]
                for wt,v in zip(beta, chosen):
                    z=v+(1,)
                    for j in range(r+1):
                        for h in range(r+1):
                            E[j][h] -= wt*z[j]*z[h]
                val = dD*determinant(E)
                den = (4*L)**r*R
                if val >= best*den and all(determinant([row[:j] for row in E[:j]])>0
                                           for j in range(1,r+2)):
                    assert val % den == 0
                    if record is None:
                        best, witness = val//den, (b,chosen[:])
                    else:
                        record(b, chosen, val//den)
                return
            wt=beta[i]
            for j in range(first, len(pool)):
                shifted,v,cost=pool[j]
                e=wt*(shifted-c0)
                if e>left:
                    break
                nw=W+wt*(cost-mincost)
                if nw>lo:
                    continue
                for h in range(r):
                    U[h]+=wt*v[h]
                chosen.append(v)
                visit(i+1,j if i+1<len(b) and b[i]==b[i+1] else 0,left-e,nw)
                chosen.pop()
                for h in range(r):
                    U[h]-=wt*v[h]
        visit(0, 0, slack, weight*mincost)
    if witness:
        verify_relaxed_winner(K, *witness, best)
        return best, witness
    return 0, None

CASES = [
    (3, [(0,1),(0,2),(1,2)]),
    (4, [(0,1),(0,2),(0,3)]),
    (4, [(0,1),(1,2),(2,3)]),
    (5, [(0,1),(1,2),(3,4)]),
    (6, [(0,1),(2,3),(4,5)]),
]

def verify(cases):
    for case in cases:
        r, exc = CASES[case]
        count = high = 0
        for mask,K in pinned_blocks(r,exc):
            d,w = simple_completion_maximum(K)
            count += 1
            if d:
                high += 1
                print("qualifying completion",case,mask,d//SCALE,isqrt(d//SCALE),w,flush=True)
        assert (count,high) == ((1,0),(4,0),(6,0),(48,0),(144,0))[case]
        print("three -5s",case,"blocks",count,"qualifying blocks",high,flush=True)

if __name__ == "__main__":
    import sys
    verify(list(map(int,sys.argv[1:])) or range(len(CASES)))
