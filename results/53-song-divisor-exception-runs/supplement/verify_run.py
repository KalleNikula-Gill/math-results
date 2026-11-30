#!/usr/bin/env python3
"""Certify a 49-digit three-integer run without a primality library."""
from functools import lru_cache
from math import gcd, isqrt, prod

# Factors chosen from p-1; their product exceeds sqrt(p).
cert={
  53718916457473619985307777824345976114273071289:[91437076094941276170914828057290562172803],
  91437076094941276170914828057290562172803:[56964361736098887092829240877],
  56964361736098887092829240877:[40404195113,2428832281],
  40404195113:[95292913],
  95292913:[13883],
  2428832281:[4271,677],
  29111506149793490821687901410338383980367801:[19280763619788585293,24216321091970009],
  19280763619788585293:[61099867,36697],
  61099867:[1131479],
  1131479:[12037],
  24216321091970009:[22028399,2851],
  22028399:[38377],
  15483423497:[1935427937],
  1935427937:[421,257],
}

def trial(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))

@lru_cache(None)
def certify(p):
    if p not in cert:
        assert p<1000000 and trial(p), p
        return
    factors=cert[p]
    F=prod(factors)
    assert (p-1)%F==0 and F*F>p and len(set(factors))==len(factors)
    for q in factors:
        certify(q)
        # Forces each prime divisor r of p to satisfy q | r-1.
        for a in range(2,100):
            if pow(a,p-1,p)==1 and gcd(pow(a,(p-1)//q,p)-1,p)==1:
                break
        else: raise AssertionError((p,q))
    # F divides r-1 for every prime r|p, so p has no divisor r <= sqrt(p).

N=1719005326639155839529848890379071235656738281248
spec=[
 (2,5,1,53718916457473619985307777824345976114273071289),
 (3,10,1,29111506149793490821687901410338383980367801),
 (5,54,2,15483423497),
]
bases=[p for p in range(2,300) if trial(p)]
for i,(p,E,small,Q) in enumerate(spec):
    assert N+i==p**E*small*Q
    certify(Q)
    assert Q>p and (small==1 or trial(small) and small<p)
    labels=[Q]+[p]*E+([small] if small>1 else [])
    U,V=bases[1],bases[E]
    assert U**p<V
    # The unchanged factor 2**(Q-1) is too large to expand; cancel it.
    G=prod(b**(d-1) for b,d in zip(bases[1:],labels[1:]))
    grouped=labels.copy()
    grouped[1]=p*p
    grouped[E]=1
    H=prod(b**(d-1) for b,d in zip(bases[1:],grouped[1:]))
    assert prod(labels)==prod(grouped)==N+i
    assert H<G and H*V**(p-1)==G*U**(p*(p-1))
    print(f'{N+i} = {p}^{E} * {small} * {Q} ; H/G=({U**p}/{V})^{p-1}')
