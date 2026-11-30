"""Exact, dependency-free check of all primes p<729 needed in the proof."""
from math import isqrt
from pathlib import Path

def isprime(n):
    return n>1 and all(n%d for d in range(2,isqrt(n)+1))

expected=[p for p in range(5,729) if isprime(p)]
lines=Path(__file__).with_name('small_witnesses.txt').read_text().splitlines()
assert len(lines)==len(expected)
for p,row in zip(expected,lines):
    label,*f=map(int,row.split())
    assert label==p
    assert sorted(f)==list(range(1,p))
    assert f[-2:]==[p-2,p-1]
    # Invert each integer product independently, not the searcher's
    # block-swapping changes or its inverse table.
    value=sum(pow(a*b,-1,p*p) for a,b in zip(f,f[1:]+f[:1]))
    assert value%(p*p)==0,(p,value)
print(f'Checked all {len(expected)} primes 3<p<729, largest {expected[-1]}.')
