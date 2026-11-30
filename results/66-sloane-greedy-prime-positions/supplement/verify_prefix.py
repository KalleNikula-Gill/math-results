"""Replay the short finite prefix and the prime checks."""
from math import gcd,isqrt
prefix=[1,3,2,5,4,7,6,11,8,13,9,14,17,10,19,12,23,15]
used={1}
for a,b in zip(prefix,prefix[1:]):
    eligible=lambda q:q not in used and gcd(a,q)==1 and q!=a+1
    assert eligible(b) and not any(eligible(q) for q in range(1,b))
    used.add(b)
oo=[(i,a,b) for i,(a,b) in enumerate(zip(prefix,prefix[1:]),1)
    if a%2 and b%2]
assert oo==[(1,1,3),(10,13,9),(17,23,15)]
ps=[(i,p) for i,p in enumerate(prefix,1) if p>=5
    and all(p%q for q in range(2,isqrt(p)+1))]
assert ps==[(4,5),(6,7),(8,11),(10,13),(13,17),(15,19),(17,23)]
assert all(i<p for i,p in ps)
print("Verified prefix, three odd-to-odd edges, and all seven prime splits.")
