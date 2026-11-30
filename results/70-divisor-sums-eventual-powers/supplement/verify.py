#!/usr/bin/env python3
"""Independent exact arithmetic replay for the A180460 disproof."""
from math import gcd, isqrt, prod

q=5444724865071564684659
u=406297463655737
cover=(3,5,17,257,65537,641,6700417)

def trial(p):
    assert p>=2 and all(p%d for d in range(2,isqrt(p)+1)),p

def prime_certificate(N,a,factors):
    assert prod(p**e for p,e in factors)==N-1
    assert pow(a,N-1,N)==1
    for p,e in factors:
        y=pow(a,(N-1)//p,N)
        assert gcd(y-1,N)==1
        print('order witness',N,'base',a,'test prime',p,'residue',y)

for p in set(cover)|{2,43,269,271,16201831}:trial(p)
prime_certificate(u,3,((2,3),(43,1),(269,1),(271,1),(16201831,1)))
prime_certificate(q,2,((2,1),(6700417,1),(u,1)))
assert 6700417%4==u%4==1 and q%8==3 and q%3==2
assert q>max(cover)+1
assert all(q%m==m-1 for m in cover[:-1]) and q%cover[-1]==1
for ell,s in zip(cover,(1,2,3,4,5,6,6)):
    assert pow(2,1<<(s-1),ell)==ell-1
    assert pow(2,1<<s,ell)==1
for U in range(64):
    # q is ±1 modulo each covering prime, so every odd v has q**v == q.
    assert any((pow(2,U,p)*(q%p)-1)%p==0 for p in cover)
print('Verified q',q,'and all 64 exponent classes for the covering')
E=2*q
assert E==10889449730143129369318
print('E',E)
print('E^5',E**5)
print('E^9',E**9)
G=E**45379
assert 45379%2 and 10**1000017<=G<10**1000018
print('E^45379 has exactly 1000018 decimal digits')
