#!/usr/bin/env python3
"""Optional independent verification of the n=51 and n=52 twin minima."""
import json
from functools import lru_cache
from math import gcd,isqrt,prod
from pathlib import Path

P=28352254429826839019508359891905756542124154226667992913078222750278633810791015627
Q=(P-1)//2
T={int(k):v for k,v in json.loads(Path(__file__).with_name('pocklington_52.json').read_text()).items()}

@lru_cache(maxsize=None)
def prime(n):
    if n<10**12:
        if n==2:
            return True
        return n>2 and n%2==1 and all(n%q for q in range(3,isqrt(n)+1,2))
    F=1
    seen=set()
    for q,e,b in T[n]:
        assert q<n and q not in seen and e>0 and prime(q)
        assert (n-1)%q==0 and pow(b,n-1,n)==1 and gcd(pow(b,(n-1)//q,n)-1,n)==1
        F*=q**e
        seen.add(q)
    return (n-1)%F==0 and F*F>n

def W(n,a,d):
    return d+prod(a+i*d for i in range(n))

assert P%2==1 and prime(P) and prime(Q)
assert W(51,3,2)==W(52,1,2)==P
for n,a,counts in ((51,3,(19,2)),(52,1,(16,0))):
    assert W(n,1,3)>P
    for d,c in enumerate(counts,1):
        for b in range(1,c+1):
            w=W(n,b,d)
            assert 2<w<P
            assert w%2==0 or pow(2,w-1,w)!=1
        w=W(n,c+1,d)
        assert w>=P and ((w==P)==((c+1,d)==(a,2)))
print('Certified the two exact minima and their common 83-digit safe prime.')
