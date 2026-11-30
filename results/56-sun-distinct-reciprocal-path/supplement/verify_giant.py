"""Replay the N=10**100 compressed witness without expanding its ladders."""
from fractions import Fraction as F
from itertools import combinations
from math import isqrt,lcm
from pathlib import Path
import json

N=10**100
roots=[
    115470053837925152901829756100391491129520350254025,
    81649658092772603273242802490196379732198249355222,
    57735026918962576450914878050195745564760175127012,
]
gaps=[
    86649587604635280962627070215200858019451304632708,
    55132204424251750058818326572025538812727927997381,
    79397423820121396691571645603995960069623001285189,
]
for D,k,g in zip((3,6,12),roots,gaps):
    h=4*(N//D)+1
    assert h-k*k==g and 0<g<2*k+1

seeds=json.loads(Path(__file__).with_name('seeds.json').read_text())
seed=next(s for s in seeds if isqrt(4*(N//s['D'])+1)**2 != 4*(N//s['D'])+1)
assert seed['D']==3
p=seed['path']
rules=seed['rules']
assert p==[2,1,3,21,8,9,5,12,15,11,18,20,7,6,4]
assert all(sum(x%a==r for a,r,b in rules)==1 for x in range(lcm(*(a for a,r,b in rules))))
expected_labels=[x for a,r,b in rules for x in range(r or a,b+1,a)]
assert sorted(p)==sorted(expected_labels)
B=[N-(N-r)%a for a,r,b in rules]
assert [N-y for y in B]==[1,3,0,8,17,5,2]
for (a,r,b),y in zip(rules,B):
    assert (y-b)%a==0 and N-a+1<=y<=N and y>=b
assert len(p)+sum((y-b)//a for (a,r,b),y in zip(rules,B))==N
assert p[:4]==[2,1,3,21] and [3,0,21] in rules and B[0]==N-1

def pair(x,y):return tuple(sorted((x,y)))

edges=list(zip(p,p[1:]))
marked={pair(a,b) for a,r,b in rules}
assert len(marked)==len(rules) and marked<={pair(x,y) for x,y in edges}
assert pair(2,1) not in marked and pair(1,3) not in marked
fixed=[x*y for x,y in edges if pair(x,y) not in marked]
terms=[a*y for (a,r,b),y in zip(rules,B)]
all_simple=fixed+terms
assert len(set(all_simple))==len(all_simple)
assert sum(map(lambda z:F(1,z),fixed))+sum(
    F(1,a*y)+F(1,a)*(F(1,b)-F(1,y)) for (a,r,b),y in zip(rules,B)
)==1

ladders=sorted((a,r,b,y) for (a,r,b),y in zip(rules,B))
def has(x,a,r,b,y):return b<x<=y and x%a==r
for a,r,b,y in ladders:
    for q in all_simple:
        t=a*a+4*q
        z=isqrt(t)
        if z*z==t and (z+a)%2==0:
            assert not has((z+a)//2,a,r,b,y)
for (a,r,b,xmax),(c,s,d,ymax) in combinations(ladders,2):
    if a==c:
        assert r!=s
        continue
    T=c*c-a*a
    for h in range(1,isqrt(T)+1):
        if T%h:continue
        k=T//h
        if k<=h or (k-h)%2:continue
        X,Y=(k-h)//2,(k+h)//2
        if (X+a)%2 or (Y+c)%2:continue
        x,y=(X+a)//2,(Y+c)//2
        assert not (has(x,a,r,b,xmax) and has(y,c,s,d,ymax))
print("N=10^100: D=3, 7 disjoint ladders, N vertices, prefix 2,1,3,N-1,N-4,N-7.")
print("Exact reciprocal sum 1; all adjacent products distinct.")
