"""Verify only the exact finite certificates in the algebraic proof."""
from fractions import Fraction
from itertools import combinations
from math import isqrt,lcm
from pathlib import Path
import json
HERE=Path(__file__).parent

def edges(p):
    return list(zip(p,p[1:]))

def check_ladders(rules,fixed):
    def in_ladder(v,a,r,b):
        return v>b and v%a==r
    for a,r,b in rules:
        for C in fixed:
            y2=a*a+4*C
            y=isqrt(y2)
            if y*y==y2 and (a+y)%2==0:
                assert not in_ladder((a+y)//2,a,r,b)
    for (a,r,b),(c,s,d) in combinations(sorted(rules),2):
        if a==c:
            assert r!=s
            continue
        N=c*c-a*a
        for h in range(1,isqrt(N)+1):
            if N%h:continue
            k=N//h
            if k<=h or (k-h)%2:continue
            X,Y=(k-h)//2,(k+h)//2
            if (X+a)%2 or (Y+c)%2:continue
            x,y=(X+a)//2,(Y+c)//2
            assert not (in_ladder(x,a,r,b) and in_ladder(y,c,s,d))

seeds=json.loads((HERE/'seeds.json').read_text())
patterns={
    3:{(3,0),(6,1),(6,4),(18,2),(18,11),(9,5),(9,8)},
    6:{(3,1),(6,0),(6,3),(9,2),(9,5),(18,8),(18,17)},
    12:{(3,2),(6,3),(12,0),(12,6),(9,1),(18,4),(18,13),(9,7)},
}
limits={3:180,6:546,12:220}
assert [s['D'] for s in seeds]==[3,6,12]
for s in seeds:
    D=s['D'];p=s['path'];rules=s['rules']
    assert {(a,r) for a,r,b in rules}==patterns[D]
    L=lcm(*(a for a,r,b in rules))
    assert all(sum((x-r)%a==0 for a,r,b in rules)==1 for x in range(L))
    labels=[]
    for a,r,b in rules:
        assert b%a==r and b>0 and a!=b
        labels+=range(r or a,b+1,a)
    assert p[:2]==[2,1] and sorted(p)==sorted(labels) and max(p)<200
    es=edges(p)
    assert sum(Fraction(1,x*y) for x,y in es)==1
    moving={tuple(sorted((a,b))) for a,r,b in rules}
    assert len(moving)==len(rules)
    assert moving<={tuple(sorted((x,y))) for x,y in es}
    fixed=[x*y for x,y in es if tuple(sorted((x,y))) not in moving]
    assert len(fixed)==len(set(fixed)) and max(fixed)==limits[D]
    check_ladders(rules,fixed)
    print("Verified sparse seed and all permanent products for D =",D)

rows=(HERE/'small_witnesses.txt').read_text().splitlines()
assert len(rows)==194
for n,line in enumerate(rows,6):
    label,*p=map(int,line.split())
    assert n==label and sorted(p)==list(range(1,n+1)) and p[:2]==[2,1]
    ps=[x*y for x,y in edges(p)]
    assert len(ps)==len(set(ps))==n-1
    assert sum(Fraction(1,q) for q in ps)==1
print("Verified all 194 small witnesses n=6..199.")
