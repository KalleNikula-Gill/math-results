#!/usr/bin/env python3
"""Exact, independent replay: no witness search required."""
from fractions import Fraction
from math import isqrt
from pathlib import Path
from itertools import permutations
import json

def prime(p):
    return p>1 and all(p%q for q in range(2,isqrt(p)+1))

here=Path(__file__).resolve().parent
ds=json.loads((here/'finite_paths.json').read_text())
P={p for p in range(13,676) if prime(p)}
assert set(map(int,ds))==P
for p in sorted(P):
    n=(p-1)//2
    interval=list(range(1,n+1))
    squares={x*x%p for x in interval}
    assert len(ds[str(p)])==2
    for e,path in zip((1,-1),ds[str(p)]):
        assert len(path)==n and sorted(path)==interval
        assert all((x*x+e*y)%p in squares for x,y in zip(path,path[1:]+path[:1]))
print(f'{len(P)} finite primes checked, {2*len(P)} exact cyclic witnesses.')

for p in (3,5,7,11):
    n=(p-1)//2
    Q={x*x%p for x in range(1,n+1)}
    for e in (1,-1):
        count=0
        for a in permutations(range(2,n+1)):
            z=(1,)+a
            count+=all((x*x+e*y)%p in Q for x,y in zip(z,z[1:]+z[:1]))
        assert count==0, (p,e)
print('Both signs are impossible at p=3,5,7,11.')

start=26
out=Fraction(start*start-3,4)-Fraction(55*start,28)
ind=Fraction(start*start-5,4)
target=4*(start+3)
assert out>target and ind>target
print(f'Analytic cutoff constants: at sqrt(p)={start}, {out}>{target} and {ind}>{target}.')
