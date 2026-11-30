#!/usr/bin/env python3
"""Exact, standard-library-only verification of A088120 conjecture (2) counterexamples."""
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path
import json

TRIAL=10**12
CASES=[
    (12,1,2,316234143227, (4,0)),
    (24,13,2,2810544143479862365081102461880640627, (22,12,5)),
    (33,4,3,174548867015437739741494347897360069928419328000000003, (26,13,3)),
    (39,19,3,178594835403529855330727066679448246115168094716749748182712320000000003, (49,32,18,7)),
]


def W(n,a,d):
    return prod(a+i*d for i in range(n))+d


def main():
    path=Path(__file__).with_name('prime_certificates.json')
    rows={int(n):v for n,v in json.loads(path.read_text()).items()}

    @lru_cache(maxsize=None)
    def prime(n):
        if n<TRIAL:
            if n==2:
                return True
            return n>2 and n%2==1 and all(n%q for q in range(3,isqrt(n)+1,2))
        seen=set()
        F=1
        for q,e,b in rows[n]:
            assert 2<=q<n and q not in seen and e>0 and prime(q)
            seen.add(q)
            assert (n-1)%q==0 and pow(b,n-1,n)==1
            assert gcd(pow(b,(n-1)//q,n)-1,n)==1
            F*=q**e
        return (n-1)%F==0 and F*F>n

    for n,a,d,p,counts in CASES:
        assert d>1 and n not in (4,5) and W(n,a,d)==p and prime(p)
        assert W(n,1,len(counts)+1)>p
        eq=[]
        for D,count in enumerate(counts,1):
            for A in range(1,count+1):
                v=W(n,A,D)
                assert 2<v<p
                assert v%2==0 or pow(2,v-1,v)!=1
            v=W(n,count+1,D)
            assert v>=p
            if v==p:
                eq.append((count+1,D))
        assert eq==[(a,d)]
        print(f'n={n} exact least prime={p}, a={a}, d={d}, tested {sum(counts)} smaller pairs.')


if __name__=='__main__':
    main()
