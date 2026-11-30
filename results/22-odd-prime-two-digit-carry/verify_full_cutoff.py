#!/usr/bin/env python3
"""Exact finite verification for the proof of the OEIS A094960 assertion."""
from math import isqrt

LOW, HIGH = 1000, 1_000_000
CAP = HIGH + HIGH // 4
prime = bytearray(b"\x01") * (CAP + 1)
prime[0] = prime[1] = 0
for p in range(2, isqrt(CAP) + 1):
    if prime[p]:
        prime[p*p:CAP + 1:p] = b"\0" * ((CAP - p*p)//p + 1)

small_primes = [p for p in range(3, LOW**2, 2) if prime[p]]
direct_least = (0, 0)
for n in range(79, LOW**2):
    for p in small_primes:
        if p > n:
            raise ArithmeticError(("counterexample", n))
        q, r = divmod(n, p)
        if q % p + r >= p:
            if p > direct_least[0]:
                direct_least = p, n
            break
    else:
        raise ArithmeticError(("no witness", n))
if any((78//p) % p + 78 % p >= p for p in small_primes if p <= 78):
    raise ArithmeticError("78 was expected to have no witness")

# Exact cumulative prime count. An unsigned 32-bit cell suffices (CAP < 2^32).
from array import array
from itertools import accumulate
pi = array("I", accumulate(prime))
min_margin = (CAP, None)
for t in range(LOW, HIGH + 1):
    k = (t - 1).bit_length()
    h = t // (2*k)
    b = t + h
    margin = pi[b] - pi[t+1] - 1 - h*h//b
    if margin <= 0:
        raise ArithmeticError(("failed sufficient certificate", t, b, margin))
    if margin < min_margin[0]:
        min_margin = margin, t
print(f"direct 79..{LOW**2-1}: PASS; max least prime {direct_least[0]} at {direct_least[1]}; 78 fails")
print(f"root bins {LOW}..{HIGH}: PASS; minimum strict margin {min_margin[0]} at {min_margin[1]}")
