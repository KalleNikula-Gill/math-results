#!/usr/bin/env python3
"""Exact checks for the ten explicit cases in Section 4 (the larger r are analytic)."""
from fractions import Fraction as F
from math import isqrt,prod
primes=(2,3,5,7,11,13,17,19,23,29)
prefix_lengths=(1,1,1,1,1,2,2,2,2,2)
for r,j in enumerate(prefix_lengths,1):
    p0=max(1<<25,prod(primes[:r])+1)
    a=prod(1-F(1,p) for p in primes[:j])
    h=sum((F(1,p) for p in primes[j:r]),F(0))
    assert h<1
    beta=a*(1-h)
    z=2**j*(1+r-j-2*h)/(1-h)-1
    v=isqrt(p0)+1
    D1=F(15,14)+F(p0.bit_length(),4)
    assert beta*(F(p0-3,2)-z*D1*v)>=4*(z*(v+2)+3),(r,j)
    print(f"{r}: prefix={j}, threshold={p0}, exact bound passes")
