#!/usr/bin/env python3
from functools import lru_cache
from math import gcd,isqrt,prod

def prime(n): return n>1 and all(n%d for d in range(2,isqrt(n)+1))
p=[]
i=2
while len(p)<200:
    if prime(i): p.append(i)
    i+=1
prim=[prod(p[:i]) for i in range(201)]
levels={v:j for j,v in enumerate(prim)}
@lru_cache(None)
def rad(n):
    r=1
    for d in p:
        if d*d>n:break
        if n%d==0:
            r*=d
            while n%d==0:n//=d
    return r*n
a=[1,2,3]
used=set(a)
rec=[(3,2,3)]
for n in range(4,75):
    x,y=a[-2:]
    c=2
    while c in used or gcd(c,x*y)!=1 or rad(c)*rad(x)*rad(y) not in levels:
        c+=1
    a.append(c);used.add(c)
    j=levels[rad(c)*rad(x)*rad(y)]
    if j>rec[-1][1]:rec.append((n,j,c))
assert rec==[(3,2,3),(4,3,5),(9,4,21),(10,5,55),(16,6,65),(21,7,357),(56,8,38),(66,9,897),(72,10,1131),(74,11,1178)]
print('First-hit triples (index, primorial level, newest term):')
for row in rec:print(*row)
print(f'Guaranteed level 200: p_200={p[-1]}, digits={len(str(prim[200]))}.')
print(prim[200])
